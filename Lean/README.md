# Formal reproduction

Tested with the official Linux x86-64 Lean 4.37.1 distribution, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Lake 5.0.0-src+6be762c and Mathlib v4.37.1. The toolchain archive lean-4.37.1-linux.tar.zst used in the baseline has digest dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1. Use the project version in lean-toolchain. Allow about 12 GB of free space with the toolchain, packages, compiled cache and optional export. Run in a fresh writable copy with symbolic links, Python 3.12+, curl, git, diff and a POSIX shell.

~~~sh
lean --version
lake --version
python3 -B setup.py
sh cache.sh
sh check.sh
python3 -B audit.py
~~~

An alternative to the third command is `python3 -B setup.py DIRECTORY` with the nine files named PACKAGE.tgz from sources.json. Each archive is verified before extraction. The checked-in manifest uses local paths. Do not run lake update. The eight transitive revisions are compared with the upstream Mathlib manifest. cache.sh obtains upstream compiled dependencies and uses the explicit community repository. It may warn about the missing Git origin in a source archive. For RC4, nine original source archives were unpacked again. Upstream compiled package builds were reused and all 63 local modules were compiled from source. The cache download route is provided for fresh machines. Its downloads were not repeated for RC4. A full source rebuild of Lean or the entire Mathlib library was not done.

check.sh runs lake build with Review4 as the default target. It compares Interface.lean (selected definitions and public theorems), Statements.lean (all designated types), Check.lean (all axiom reports) and Values.lean (small rational coefficients) with the text files. Inspect reports when output formatting differs. Check.lean designates 599 named checks. Named checks count intermediate and auxiliary results. They are neither independent discoveries nor a count of all definitions.

## Independent checking

The reference executables are listed with SHA-256 digests in checkerhash.txt. They are installed in the tested Lean distribution, outside the project. Check executable locations before starting. Starting in the prepared directory, run

~~~sh
WITH_LEAN4LEAN=1 sh replay_export.sh
~~~

This exports the exact names from Check.lean using leanexport 3.1.0, confirms the names occur as theorems, inspects the allowed axiom declarations and accounts for different declaration-count conventions. It runs the Rust checker Nanoda (nanoda_bin 0.4.31), the Lean default kernel through leanchecker and, with the flag, Lean4Lean on the portable export. The temporary NDJSON file occupies about 477 MiB. The script deletes it on exit. For manual inspection, retain a copy with

~~~sh
set -- $(awk '/^#print axioms /{print $3}' Check.lean)
lake env leanexport Review4 -- "$@" > cert.ndjson
python3 -B export_inventory.py cert.ndjson Check.lean
python3 -B count_export.py cert.ndjson
python3 -B paths.py cert.ndjson
nanoda_bin nanoda.json
leanchecker --from-export cert.ndjson
lean4lean --import cert.ndjson
~~~

The Lean4Lean invocation reads the portable object. Using a binary module directly is a different protocol. Compare coverage, allowed axioms and acceptance, as traversal order can affect byte digests. The recorded export digest identifies the run. The independent checkers validate the supplied terms against the exported statements. Extraction, the agreement of those statements with the intended definitions, and interpretation of the paper require separate scrutiny. See [the map](../PROOF_MAP.md).

## Structural checks and reference paths

With no optional argument, `python3 -B audit.py` performs the self-contained local structural checks. No earlier manuscript or source release is needed for the proof replays. The optional historical comparison supported by the script is not required and its input is not included.

The paths.py step reads the portable export and traces selected references through terms and types. It needs working memory for approximately 9 million expression nodes and may take a minute. The script checks reference paths separately from type checking. The recorded kernel runs used a shared portable file, with its bytes compared against an export from a separate project rebuild. Binary hashes apply to the Linux executables used here.
