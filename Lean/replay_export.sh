#!/bin/sh
# From this directory after a successful build. The portable file is temporary.
set -eu
export LEAN_NUM_THREADS=3
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
set -- $(awk '/^#print axioms /{print $3}' Check.lean)
test "$#" = 599
lake env leanexport Review4 -- "$@" > "$work/cert.ndjson"
python3 -B export_inventory.py "$work/cert.ndjson" Check.lean
python3 -B count_export.py "$work/cert.ndjson"
python3 -B paths.py "$work/cert.ndjson"
cp nanoda.json "$work/"
(cd "$work" && nanoda_bin nanoda.json)
echo "nanoda_bin accepted the export."

leanchecker --from-export "$work/cert.ndjson"
if [ "${WITH_LEAN4LEAN:-0}" = 1 ]; then
  lean4lean --import "$work/cert.ndjson"
fi
