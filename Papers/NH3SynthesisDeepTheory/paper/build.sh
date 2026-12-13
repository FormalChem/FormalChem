#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

TEX_BIN="${TECTONIC:-tectonic}"

compile_tex() {
  local dir="$1"
  local file="$2"
  if command -v "$TEX_BIN" >/dev/null 2>&1; then
    (cd "$dir" && "$TEX_BIN" -X compile "$file")
  elif command -v pdflatex >/dev/null 2>&1; then
    (
      cd "$dir"
      pdflatex -interaction=nonstopmode -halt-on-error "$file"
      if [ "$file" = "main.tex" ] && command -v bibtex >/dev/null 2>&1; then
        bibtex main
        pdflatex -interaction=nonstopmode -halt-on-error "$file"
        pdflatex -interaction=nonstopmode -halt-on-error "$file"
      fi
    )
  else
    echo "Error: neither tectonic nor pdflatex found on PATH." >&2
    exit 1
  fi
}

for fig in fig1.tex fig2.tex fig3.tex fig4.tex; do
  echo "==> Compiling figs/$fig"
  compile_tex "figs" "$fig"
done

echo "==> Compiling main.tex"
compile_tex "." "main.tex"
echo "==> Done: main.pdf"
