#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

targets=(ChemPaperLib GACPersistence)
for lib in Papers Conjectures ComparatorChallenges; do
  if [[ -d "$lib" && -n "$(find "$lib" -type f -name '*.lean' -print -quit)" ]]; then
    targets+=("$lib")
  fi
done
exec lake build "${targets[@]}"
