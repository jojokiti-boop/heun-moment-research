#!/bin/sh
set -eu
export SOURCE_DATE_EPOCH=1798378320
export TZ=UTC
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp Paper_A_RC4.tex "$tmp/"
(
 cd "$tmp"
 for n in 1 2 3; do
   pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Paper_A_RC4.tex >run.log || { tail -35 run.log; exit 1; }
 done
 if grep -E 'Overfull|Undefined control sequence|There were undefined|Rerun to get|Missing character' run.log; then exit 1; fi
 grep 'Output written' run.log
)
if [ "${1:-}" = "--output" ]; then
  test ! -e "$2"
  cp "$tmp/Paper_A_RC4.pdf" "$2"
else
  cmp "$tmp/Paper_A_RC4.pdf" Paper_A_RC4.pdf
  echo "PDF byte comparison passed."
fi
