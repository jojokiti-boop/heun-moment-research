#!/bin/sh
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for test in exact enclose UniqueSpin; do
  python3 -B "$test.py" >"$tmp/$test.txt"
  diff -u "$test.txt" "$tmp/$test.txt"
  cat "$tmp/$test.txt"
done
