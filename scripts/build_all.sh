#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

targets=(FormalChem GACPersistence Papers Conjectures ComparatorChallenges)
exec lake build "${targets[@]}"
