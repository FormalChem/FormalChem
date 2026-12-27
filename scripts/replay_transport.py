"""Replay the v0.9.0 equivalences in separate source and migration environments."""
import argparse
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

import audit
from audit import V090_SOURCE as SOURCE, V090_MIGRATION as MIGRATION, blob, git, require
from check_repo import EXPR_AST, FINGERPRINT_FORMAT, FINGERPRINT_LOCK, ROOT, read_fingerprints, unique_entries

# Only the frozen names are translated. The whole remaining expression, including
# universe parameters, binders and projection indices, must agree byte for byte.
ORIGINAL = {
    "ModelAssumptions": "Chemlib.Dynamics.LaSalle.ModelAssumptions",
    "forwardSemiflow": "FormalChem.Dynamics.GlobalAttractor.forwardSemiflow",
    **{n: "FormalChem.Dynamics.PoincareBendixson." + n
       for n in ("oscillatorModel", "spiralModel", "SeparatedAt")},
}
SUFFIXES = {
    "ModelAssumptions": ["flow", "solves", "mk"],
    "forwardSemiflow": ["_proof_1", "_proof_2", "_proof_3"],
    "oscillatorModel": ["_proof_1"],
    "spiralModel": ["_proof_1"],
}
FROZEN = {"Legacy." + n + suffix: old + suffix for n, old in ORIGINAL.items()
          for suffix in [""] + ["." + s for s in SUFFIXES.get(n, [])]}


def restore(ast):
    def encode(name):
        return "a." + ".".join(json.dumps(component) for component in name.split("."))

    for name, old in ORIGINAL.items():
        ast = ast.replace(encode("Legacy." + name), encode(old))
    if ast.startswith("ind "):
        ast = ast.replace("[Legacy.ModelAssumptions.mk]", "[" + ORIGINAL["ModelAssumptions"] + ".mk]")
    return ast


PROBE = r"""
set_option maxHeartbeats 0
run_cmd do
  let dir := System.FilePath.mk (← IO.getEnv "TRANSPORT_DIR").get!
  let ast ← IO.FS.Handle.mk (dir / "ast") .write
  for name in (← IO.FS.lines (dir / "names")) do
    let .thmInfo c ← getConstInfo name.toName | throwError "missing theorem {name}"
    ast.putStrLn (name ++ "\t" ++ (← typeAst c.levelParams c.type))
  let frozen ← IO.FS.Handle.mk (dir / "frozen") .write
  for name in (← IO.FS.lines (dir / "dependencies")) do
    let c ← getConstInfo name.toName
    let ty ← typeAst c.levelParams c.type
    let val ← match c with
      | .defnInfo v => typeAst c.levelParams v.value
      | .inductInfo v => pure s!"ind {v.numParams} {v.numIndices} {v.ctors} {v.isRec}"
      | .ctorInfo v => pure s!"ctor {v.cidx} {v.numParams} {v.numFields}"
      | .thmInfo _ => pure "proof"
      | _ => throwError "unknown kind {name}"
    frozen.putStrLn (toJson [name, ty, val] |>.compress)
  let env ← getEnv
  let out ← IO.FS.Handle.mk (dir / "endpoints") .write
  let rows ← IO.FS.lines (dir / "pairs")
  let mut banned : NameSet := {}
  for row in rows do
    banned := banned.insert (row.splitOn "\t").head!.toName
  for row in rows do
    let [target, bridge] := row.splitOn "\t" | throwError "bad transport pair"
    let .thmInfo c ← getConstInfo bridge.toName | throwError "missing {bridge}"
    let t := c.type.consumeMData
    unless t.isAppOfArity `Iff 2 do throwError "expected closed Iff: {bridge}"
    let lhs ← typeAst c.levelParams t.getAppArgs[0]!
    let rhs ← typeAst c.levelParams t.getAppArgs[1]!
    let ax ← collectAxioms bridge.toName
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unapproved axioms {bridge} {ax}"
    let mut seen : NameSet := {}
    let mut todo := #[bridge.toName]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if banned.contains n then throwError "uses conclusion {n} in {bridge}"
      let some idx := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[idx.toNat]!
      unless (`FormalChem).isPrefixOf m || (`FormalChemTest).isPrefixOf m do continue
      let dep ← getConstInfo n
      todo := todo ++ dep.getUsedConstantsAsSet.toList.toArray
    out.putStrLn (toJson [target, lhs, rhs] |>.compress)
"""


def snapshot(folder, rev, cache):
    """Use Git sources at rev. Share only identical dependency pins and let Lake check build traces."""
    files = ["FormalChem", "FormalChem.lean", "FormalChemTest", "lean-toolchain",
             "lake-manifest.json", "lakefile.toml"]
    archive = git(ROOT, "archive", rev, "--", *files)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tree:
        tree.extractall(folder, filter="data")
    packages = folder / ".lake/packages"
    packages.mkdir(parents=True)
    for dep in json.loads((folder / audit.MANIFEST).read_bytes())["packages"]:
        name = dep["name"]
        candidate = cache / ".lake/packages" / name
        if candidate.is_dir() and git(candidate, "rev-parse", "HEAD").decode().strip() == dep["rev"]:
            (packages / name).symlink_to(candidate, target_is_directory=True)
    if (packages / "chemlib").exists() and (cache / ".lake/build").is_dir():
        shutil.copytree(cache / ".lake/build", folder / ".lake/build")
    if not (packages / "mathlib").exists():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=folder, check=True)
    targets = ["FormalChem"]
    if rev == MIGRATION:
        targets.append(audit.TRANSPORT.replace("/", "."))
    subprocess.run(["lake", "build", *targets], cwd=folder, check=True)


def probe(rev, lock, pairs, cache):
    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory).resolve()
        snapshot(folder, rev, cache)
        modules = sorted(".".join(p.relative_to(folder).with_suffix("").parts)
                         for p in (folder / "FormalChem").rglob("*.lean"))
        modules.append("Chemlib.Dynamics.LaSalle")
        if pairs:
            modules.append(audit.TRANSPORT.replace("/", "."))
        code = "module\n" + "".join(f"import all {m}\n" for m in modules) + EXPR_AST + PROBE
        frozen = FROZEN.keys() if pairs else FROZEN.values()
        (folder / "dependencies").write_text("".join(n + "\n" for n in frozen))
        (folder / "names").write_text("".join(n + "\n" for n in lock))
        (folder / "pairs").write_text("".join(n + "\t" + e["proof"] + "\n" for n, e in pairs.items()))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], input=code,
                       text=True, cwd=folder, env=dict(os.environ, TRANSPORT_DIR=str(folder)), check=True)
        with (folder / "ast").open("rb") as stream:
            actual = read_fingerprints(stream, [("standard_only", "", n) for n in lock])
        require(actual == lock, f"kernel fingerprints differ at {rev}")
        ast = dict(line.split("\t", 1) for line in (folder / "ast").read_text().splitlines())

        def rows(file, names):
            data = list(map(json.loads, (folder / file).read_text().splitlines()))
            result = {n: (a, b) for n, a, b in data}
            require(len(result) == len(data) and result.keys() == set(names), f"incomplete {file} at {rev}")
            return result

        return ast, rows("frozen", frozen), rows("endpoints", pairs)


def lock_at(rev):
    obj = json.loads(blob(ROOT, rev, str(FINGERPRINT_LOCK)), object_pairs_hook=unique_entries)
    require(obj["schema_version"] == 1 and obj["format"] == FINGERPRINT_FORMAT, "invalid lock format")
    return obj["fingerprints"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cache", type=Path, help="optional prebuilt source checkout")
    args = parser.parse_args()
    head = git(ROOT, "rev-parse", "HEAD").decode().strip()
    require(git(ROOT, "rev-parse", MIGRATION + "^@").decode().splitlines() == [SOURCE]
            and audit.is_ancestor(ROOT, MIGRATION, head), "unexpected migration ancestry")
    before, after = lock_at(SOURCE), lock_at(MIGRATION)
    require(len(before) == 5835 and before.keys() == after.keys(), "protected names changed")
    manifest = audit.transport_manifest(ROOT, MIGRATION, before, after)
    require(len(manifest) == 24, "expected 24 equivalences")
    current = lock_at(head)
    require(all(current.get(n) == v for n, v in after.items()), "unexplained post-migration drift")
    old, original, _ = probe(SOURCE, before, {}, (args.source_cache or ROOT).resolve())
    new, frozen, endpoints = probe(MIGRATION, after, manifest, ROOT)
    for name, values in frozen.items():
        require(tuple(map(restore, values)) == original[FROZEN[name]], f"changed frozen definition: {name}")
    for name, (left, right) in endpoints.items():
        require(restore(left) == old[name] and right == new[name], f"wrong transport endpoints: {name}")
    print(f"Verified {len(after)} protected declarations, {len(frozen)} frozen declarations, "
          f"{len(endpoints)} equivalences (standard_only, no conclusion dependencies)")


if __name__ == "__main__":
    main()
