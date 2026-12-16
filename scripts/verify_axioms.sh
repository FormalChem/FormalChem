#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
root=$(cd "$(dirname "$0")/.." && pwd)

# Manual audits refresh the selected module. Isolated probes supply their own oleans.
PYTHONPATH="$root/scripts" exec python3 -B - "$@" <<'PY'
import argparse
from pathlib import Path
import subprocess
import sys

from check_repo import REGISTRY, ROOT, identifier, kernel_probe, registry_entries

parser = argparse.ArgumentParser(prog="verify_axioms.sh", allow_abbrev=False)
mode = parser.add_mutually_exclusive_group(required=True)
mode.add_argument("--profile", choices=["standard_only", "megatheorems"])
mode.add_argument("--check-statement", action="store_true")
parser.add_argument("--registry", type=Path, default=ROOT / REGISTRY)
parser.add_argument("--no-build", action="store_true", help="use an already compiled module")
parser.add_argument("module")
parser.add_argument("declarations", nargs="+")
args = parser.parse_args()
if not all(identifier(name) for name in [args.module, *args.declarations]):
    sys.exit("invalid Lean identifier")
try:
    active = registry_entries(args.registry)
    if not args.no_build:
        subprocess.run(["lake", "build", "+" + args.module], cwd=ROOT, check=True)
    rows = [(args.profile or "statement", args.module, n) for n in args.declarations]
    kernel_probe([], rows, [], active)
except (OSError, ValueError, subprocess.CalledProcessError) as exc:
    sys.exit(str(exc))
PY
