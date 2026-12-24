#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

python3 -B - <<'PY'
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile

suite = Path("FormalChemTest")
barrel = suite / "All.lean"
modules = sorted(set(suite.glob("*.lean")) - {barrel})
if not modules:
    sys.exit("No test modules found in FormalChemTest/")
imports = barrel.read_text(encoding="utf-8").splitlines()
for path in modules:
    if not any(re.fullmatch(rf"(?:(?:public|meta)\s+)*import\s+FormalChemTest\.{path.stem}", line)
               for line in imports):
        sys.exit(f"Missing import for {path} in {barrel}")

# Reuse an existing library build when invoked inside a Lean environment.
lean = ["lean", "-j", "1", "-DwarningAsError=true", "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false"]
prefix = [] if os.environ.get("LEAN_PATH") else ["lake", "env"]
with tempfile.TemporaryDirectory() as out:
    (Path(out) / suite).mkdir()
    for path in [*modules, barrel]:
        if path == barrel:
            # Lake prepends build directories. Put fresh tests ahead of any cached copies.
            if prefix:
                os.environ["LEAN_PATH"] = subprocess.check_output(
                    [*prefix, "printenv", "LEAN_PATH"], text=True
                ).strip()
            os.environ["LEAN_PATH"] = out + os.pathsep + os.environ["LEAN_PATH"]
            prefix = []
        print(f"Checking {path}", flush=True)
        target = Path(out) / path.with_suffix(".olean")
        subprocess.run([*prefix, *lean, "-o", target, path], check=True)
PY
