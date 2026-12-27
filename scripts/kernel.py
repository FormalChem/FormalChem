"""Export public FormalChem declaration types from Lean's elaborated environment."""
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile


TYPE_INDEX = r"""
import Lean
open Lean Meta Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let output ← IO.FS.Handle.mk (← IO.getEnv "TYPE_ROWS").get! .write
  liftTermElabM do
    for (n, c) in env.constants.map₁ do
      unless (`FormalChem).isPrefixOf n && !isPrivateName n && !n.isInternal do continue
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`FormalChem).isPrefixOf mod do continue
      let kind := match c with
        | .thmInfo _ => "theorem"
        | .defnInfo v => if v.hints matches .abbrev then "abbrev" else "def"
        | .opaqueInfo _ => "opaque"
        | .inductInfo _ => if isClass env n then "class" else
            if isStructure env n then "structure" else "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "recursor"
        | .axiomInfo _ => "axiom"
        | .quotInfo _ => "quot"
      let kind ← if c.isDefinition && (← Meta.isInstance n) then pure "instance" else pure kind
      forallTelescope c.type fun xs body => do
        let mut classes := #[]
        let mut hyps := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isInstImplicit then
            if let some h := d.type.getAppFn.constName? then classes := classes.push h
          if ← isProp d.type then
            hyps := hyps ++ d.type.getUsedConstants
          else if !d.binderInfo.isInstImplicit then
            -- Include typed parameters such as (N : ReactionNetwork S).
            if let some h := d.type.getAppFn.constName? then hyps := hyps.push h
        let names (a : Array Name) := toJson (a.map toString)
        output.putStrLn (Json.arr #[toJson n.toString, toJson mod.toString, toJson kind,
          names classes, names hyps, toJson (body.getAppFn.constName?.map toString),
          names body.getUsedConstants, names c.type.getUsedConstants]).compress
"""


ROOT = Path(__file__).resolve().parents[1]


def type_index_bytes() -> bytes:
    """Read elaborated types for every library module, including unexported modules."""
    modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                     for p in (ROOT / "FormalChem").rglob("*.lean"))
    if not modules:
        raise ValueError("run from the FormalChem repository root")
    # Ordinary module imports hide theorem bodies behind axiomInfo.
    # Request full information for FormalChem only, leaving Mathlib dependencies public.
    source = "module\n" + "".join(f"import all {m}\n" for m in [*modules, "FormalChem"]) + TYPE_INDEX
    keys = "name module kind classes hyps concl_head concl_consts all_consts".split()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "types.jsonl"
        result = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True, cwd=ROOT,
                                env=dict(os.environ, TYPE_ROWS=str(path)),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise ValueError("[type-index] probe failed: " + result.stdout[:3000])
        try:
            with path.open(encoding="utf-8") as rows:
                decls = [dict(zip(keys, json.loads(row), strict=True)) for row in rows]
        except (OSError, TypeError, ValueError) as exc:
            raise ValueError(f"[type-index] invalid probe output: {exc}") from exc
    if not decls:
        raise ValueError("empty type index")
    if len({decl["name"] for decl in decls}) != len(decls):
        raise ValueError("[type-index] duplicate declaration")
    for decl in decls:
        for key in ("classes", "hyps", "concl_consts", "all_consts"):
            decl[key] = sorted(set(decl[key]))
    decls.sort(key=lambda d: d["name"])
    return json.dumps(dict(schema_version=1, declaration_count=len(decls), declarations=decls),
                      ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def deterministic_gzip(data: bytes) -> bytes:
    compressed = bytearray(gzip.compress(data, compresslevel=6, mtime=0))
    if compressed[:8] != bytes.fromhex("1f8b080000000000"):
        raise ValueError("unexpected gzip header")
    compressed[9] = 0xff  # OS unknown, independent of the build host
    return bytes(compressed)


def export_type_index(out_path):
    data = type_index_bytes()
    target = ROOT / out_path
    compressed = deterministic_gzip(data)
    target.write_bytes(compressed if target.suffix.lower() == ".gz" else data)
    count = json.loads(data)["declaration_count"]
    print(f"{count} declarations, {len(data)} JSON bytes, {len(compressed)} gzip bytes")


if __name__ == "__main__":
    import argparse
    import time

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--type-index", action="store_true", required=True,
                        help="generate catalog/type_index.json.gz after building FormalChem")
    parser.parse_args()
    start = time.monotonic()
    export_type_index("catalog/type_index.json.gz")
    print(f"Elapsed: {time.monotonic() - start:.3f}s")
