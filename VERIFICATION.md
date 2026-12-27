# Verification scope and reproducibility

The enclosed TeX and PDF are the RC4 literature revision. The mathematical statement and proof sources remain unchanged from the RC4 verification runs: all 67 Lean files (63 project modules and four reader/query files), pinned dependencies and expected statements/axioms, and the finite diagnostics are unchanged. The modification is a literature comparison update, not an additional proof or research result. The manifest in this record covers every payload except itself.

## Formal verification

The retained RC4 checks used Linux x86-64 Lean 4.37.1 (commit 6be762c4573d467cf3159beda61a8e74cc269a36), Mathlib v4.37.1 and cached upstream dependencies. All 63 project modules built from source in the reported independent RC4 run. All 599 designated types and axiom reports, interfaces and small rational values matched. The portable export was 499,524,993 bytes, SHA-256 `ae4b6d8c53d7c6d1fb99a3de8d27893ebb3a176ba6bf114266a5ae0ca4958613`. Nanoda accepted 64,417 expanded declarations; Lean's default kernel accepted the export; Lean4Lean accepted 62,238 declarations using its grouping convention. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the reported dependency axioms. These totals include dependencies; the 599 names include auxiliary checks. The original portable export and verifier binaries are not bundled; use Lean/replay_export.sh to regenerate. Executable hashes, full named types and axiom reports are in Lean/. Selected syntactic dependency paths (not evidence of logical indispensability) are in records/paths.txt.

This literature revision does not claim a new full Lean or Mathlib build. Its fresh local structural audit checked the 63 modules, all 599 statement and axiom queries, and the source/import screen. See records/structural.txt.

## Exact finite diagnostics

`checks/check.sh` re-executes the three independent finite diagnostic scripts with assertions and compares each output against its fixture. The literature revision re-executed these successfully: exact integer/rational checks through j=8 and unused dimensions/degree pairs, two mutation controls, 18 exact rational enclosures, and 90 parameter/dimension cases, 990 normalized traces, 45 jet matrices, 315 commutators and 5,445 jet moments. These checks do not replace the general mathematical proof. The optional elliptic diagnostic includes a separately identified floating-point test; it is not an enclosure or part of the theorem's proof.

## PDF reproduction

The included PDF was built in three passes with shell escape disabled, pdfTeX 1.40.26 (TeX Live 2025/dev/Debian), Latin Modern and AMS fonts. `SOURCE_DATE_EPOCH=1798378320`, `TZ=UTC`, as recorded in paper/build.sh. A second build in a separate directory yielded identical bytes. Both 16 pages and mathematical source are available. The final compiler output had no unresolved references, overfull lines or missing characters; the epstopdf warning about disabled shell escape was harmless (no EPS conversion). On a TeX installation lacking a prebuilt pdfLaTeX format, a format was generated from its installed pdflatex.ini and the installed Latin Modern and AMS cm/cmextra/symbols/latxfont/euler font maps; these system fonts and formats are not included. On another TeX distribution the bytewise comparison may fail although compilation succeeds; use the output option of paper/build.sh to create a separate PDF. SHA-256 of the enclosed manuscript TeX is `ca1cfd9a6a44ca312fbf06fda1c770b8454051a5b56e048d0e3869c93489a48e`; PDF `defe7586f345593ed577a39c19d902ca1c01c59dc9181b2cd2ac0351a938e691`.

## Boundary

The full proof-to-statement correspondence, original interpretation and historical priority remain distinct from recorded machine proof-checking. General singular-value identification, elements of the form analysis and some steps of the alternative finite-spin argument are ordinary mathematical proofs rather than wholly formalized steps; see paper §7 and PROOF_MAP.md. No independent human referee review or scholarly authorship is implied. The claims concern only the stated trace problem.
