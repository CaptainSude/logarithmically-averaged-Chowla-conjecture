#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=chowla-all-orders
mkdir -p build
for pass in 1 2 3; do
  echo "pdfLaTeX pass $pass"
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=build "paper/$base.tex" > build/typeset.txt || {
      tail -80 build/typeset.txt
      exit 1
    }
done
if grep -E 'undefined references|Citation .* undefined|Reference .* undefined|multiply defined|Missing character:' "build/$base.log"; then
  exit 1
fi
for pdf in "paper/$base.pdf" "build/$base.pdf"; do
  echo "$pdf"
  pdfinfo "$pdf" | grep -E '^(Title|Pages):'
  pdftotext "$pdf" - | grep -i 'Chowla conjecture' > /dev/null
done
