#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
root=$(cd "$(dirname "$0")/.." && pwd)
registry="$root/.lake/packages/chemlib/Chemlib/Megatheorems/registry.yaml"
usage() {
  echo "usage: $0 (--profile standard_only|megatheorems | --check-statement) [--registry path] module decl [decl ...]" >&2
  exit 2
}

case ${1:-} in
  --profile)
    case ${2:-} in standard_only|megatheorems) mode=$2 ;; *) usage ;; esac
    shift 2 ;;
  --check-statement) mode=statement; shift ;;
  *) usage ;;
esac
if [[ ${1:-} == --registry ]]; then
  (( $# >= 2 )) || usage
  registry=$2
  shift 2
fi
(( $# >= 2 )) || usage
module=$1
shift
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

# Validate CLI input and the complete registry before interpolating a module name into Lean.
PYTHONPATH="$root/scripts" python3 -B - "$registry" "$tmp" "$module" "$@" <<'PY'
import sys
from pathlib import Path
from check_repo import identifier, registry_entries

registry, tmp, module, *names = sys.argv[1:]
if not all(identifier(n) for n in [module, *names]):
    sys.exit("invalid Lean identifier")
try:
    active = registry_entries(Path(registry))
except (OSError, ValueError) as exc:
    sys.exit(f"invalid registry: {exc}")
directory = Path(tmp)
(directory / "declarations").write_text("".join(n + "\n" for n in names))
(directory / "active").write_text("".join(f"{n}\t{m}\n" for n, m in active.items()))
PY

cd "$root"
lake build "+$module"
printf 'import %s\n' "$module" > "$tmp/Audit.lean"
cat >> "$tmp/Audit.lean" <<'LEAN'
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let some dir ← IO.getEnv "FORMALCHEM_AUDIT_DIR" | throwError "missing audit directory"
  let some moduleName ← IO.getEnv "FORMALCHEM_AUDIT_MODULE" | throwError "missing module"
  let some mode ← IO.getEnv "FORMALCHEM_AUDIT_MODE" | throwError "missing audit mode"
  let env ← getEnv
  let owner := fun (name : Name) => do
    let idx ← env.getModuleIdxFor? name
    env.header.moduleNames[idx.toNat]?
  let standard := [`propext, `Classical.choice, `Quot.sound]
  let active := (← IO.FS.readFile (dir ++ "/active")).splitOn "\n"
  let declarations := (← IO.FS.readFile (dir ++ "/declarations")).splitOn "\n"
  let mut checked := ""
  for decl in declarations.filter (!·.isEmpty) do
    let name := decl.toName
    let some info := env.find? name | throwError "unknown declaration {name}"
    let some origin := owner name | throwError "missing defining module for {name}"
    unless origin == moduleName.toName do
      throwError "{name} is defined in {origin}, expected {moduleName}"
    if mode == "statement" then
      IO.println s!"[statement] {name}"
    else
      unless info matches .thmInfo _ do
        throwError "{name} is not a theorem"
      let axioms ← collectAxioms name
      for ax in axioms do
        if [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler].contains ax then
          throwError "{name} depends on forbidden axiom {ax}"
        unless standard.contains ax do
          let some axOrigin := owner ax | throwError "missing defining module for {ax}"
          unless mode == "megatheorems" && active.contains s!"{ax}\t{axOrigin}" do
            throwError "{name} depends on unapproved axiom {ax} from {axOrigin}"
      IO.println s!"[{mode}] {name} {axioms}"
    checked := checked ++ decl ++ "\n"
  IO.FS.writeFile (dir ++ "/checked") checked
LEAN

FORMALCHEM_AUDIT_DIR="$tmp" FORMALCHEM_AUDIT_MODULE="$module" FORMALCHEM_AUDIT_MODE="$mode" \
  lake env lean --stdin < "$tmp/Audit.lean"
cmp "$tmp/declarations" "$tmp/checked"
