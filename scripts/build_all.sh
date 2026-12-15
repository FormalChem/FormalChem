#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

# The accompanying papers, conjectures and comparator challenges (and the
# GACPersistence base) now live in the companion repository FormalChem-Research;
# this core library builds a single target.
exec lake build FormalChem
