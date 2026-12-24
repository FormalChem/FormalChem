#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
shopt -s nullglob
files=(Examples/*.lean)
if (( ${#files[@]} == 0 )); then
    echo "No Lean files found in Examples/" >&2
    exit 1
fi

compiler=(lake env lean -j 1)
if [[ -n "${LEAN_PATH:-}" ]]; then
    compiler=(lean -j 1)
fi
for path in "${files[@]}"; do
    echo "Checking $path"
    "${compiler[@]}" -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$path"
done
