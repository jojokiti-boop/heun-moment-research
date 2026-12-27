#!/bin/sh
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lean --version
lake --version
lake env lean --version
lake build
lake env lean Interface.lean > "$work/interface"
diff -u interface.txt "$work/interface"
lake env lean Statements.lean > "$work/statements"
diff -u statements.txt "$work/statements"
lake env lean Check.lean > "$work/axioms"
diff -u axioms.txt "$work/axioms"
cat "$work/axioms"
lake env lean Values.lean > "$work/values"
diff -u values.txt "$work/values"
echo 'All axiom reports and coefficient values match.'

