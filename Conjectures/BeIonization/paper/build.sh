#!/usr/bin/env bash
# Build the ChemRxiv preprint PDF from main.tex + refs.bib.
#
# Requires a TeX engine that runs pdflatex + bibtex. Two routes:
#
#   (1) Tectonic (self-contained, used for the reference build):
#         tectonic -X compile main.tex
#       Produces main.pdf with the bibliography resolved automatically.
#
#   (2) A standard TeX Live installation (pdflatex + bibtex):
#         pdflatex main
#         bibtex   main
#         pdflatex main
#         pdflatex main
#
# This script tries tectonic first and falls back to pdflatex/bibtex.
set -euo pipefail
cd "$(dirname "$0")"

if command -v tectonic >/dev/null 2>&1; then
    tectonic -X compile main.tex
elif command -v pdflatex >/dev/null 2>&1 && command -v bibtex >/dev/null 2>&1; then
    pdflatex -interaction=nonstopmode main.tex
    bibtex main
    pdflatex -interaction=nonstopmode main.tex
    pdflatex -interaction=nonstopmode main.tex
    # Keep the folder pristine: retain only the sources and the PDF.
    rm -f main.aux main.bbl main.blg main.log main.out main.toc
else
    echo "No LaTeX engine found (need tectonic, or pdflatex + bibtex)." >&2
    exit 1
fi

echo "Wrote main.pdf"
