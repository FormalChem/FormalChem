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


def export_type_index(out_path):
    """Index every library module, including modules not yet in a barrel.

    Distribute compressed UTF-8 JSON. The repository checks the decoded payload.
    """
    target = Path(out_path)
    modules = sorted(".".join(p.with_suffix("").parts)
                     for p in Path("FormalChem").rglob("*.lean"))
    if not modules:
        raise ValueError("run from the FormalChem repository root")
    # Ordinary module imports hide theorem bodies behind axiomInfo.
    # Request full information for FormalChem only, leaving Mathlib dependencies public.
    source = "module\n" + "".join(f"import all {m}\n" for m in [*modules, "FormalChem"]) + TYPE_INDEX
    keys = "name module kind classes hyps concl_head concl_consts all_consts".split()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "types.jsonl"
        result = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                                env=dict(os.environ, TYPE_ROWS=str(path)),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(result.stdout[:3000] or "type probe failed")
        with path.open(encoding="utf-8") as rows:
            decls = [dict(zip(keys, json.loads(row), strict=True)) for row in rows]
    if not decls:
        raise ValueError("empty type index")
    for decl in decls:
        for key in ("classes", "hyps", "concl_consts", "all_consts"):
            decl[key] = sorted(set(decl[key]))
    decls.sort(key=lambda d: d["name"])
    data = json.dumps(dict(schema_version=1, declaration_count=len(decls), declarations=decls),
                      ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    compressed = gzip.compress(data, compresslevel=6, mtime=0)
    target.write_bytes(compressed if target.suffix == ".gz" else data)
    print(f"{len(decls)} declarations, {len(data)} JSON bytes, {len(compressed)} gzip bytes")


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
