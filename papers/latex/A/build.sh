#!/bin/sh
set -eu
export SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1
latex_pass() {
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex > "$1.txt" || { tail -50 "$1.txt"; exit 1; }
}
latex_pass pass1
bibtex main
latex_pass pass2
latex_pass pass3
grep -E 'Warning|Overfull|Underfull|Output written' main.log || true
