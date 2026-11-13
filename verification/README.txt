Original v1 validation receipts; metadata-only v1a revision

The runtime commands and machine-readable receipts in this directory retain their original v1 identities and bytes. They were not rerun or relabeled for v1a. METADATA-ONLY-v1a.txt binds the current metadata revision to that tested snapshot and lists all changed paths.

build.txt and axioms.txt are verbatim outputs from the tested v1 source/configuration snapshot.
Commands: LEAN_NUM_THREADS=2 lake build; lake env lean SolutionAxioms.lean.
The successful final-folder build reused the successful canonical master build ending 2026-11-12 18:23:19 UTC.
reused-green-build.json identifies that predecessor receipt and its original build-log SHA-256.
Project .lake/build and prebuilt dependency caches were copied only within the fixed Colab VM.
The v1 proof-family sources were byte-identical to that predecessor. Challenge, Solution, SolutionAxioms and lakefile.lean were the four changed Lean frontend/configuration files; the final v1 build validated those bytes. All these source/configuration bytes are unchanged in v1a.
At the v1 freeze, SOURCE-SHA256SUMS and source-sha256.txt were identical and covered every tested source/metadata file. In v1a, the root SOURCE-SHA256SUMS is regenerated for current metadata; source-sha256.txt retains the tested v1 manifest unchanged.
binding.json binds the tested v1 bytes to the exact source manifest used by both final runtime commands. Its source-match flags describe that original v1 snapshot, not the metadata-revised v1a tree.
This was a cache-reusing closure check, not a clean-build claim. The separate clean rebuild PID 293857 was still running when the receipt was written; its result is not used here.
No v1 proof source or configuration changed after its successful final build; only verification records and checksum manifests were generated afterward. The subsequent v1a metadata edits are recorded separately in METADATA-ONLY-v1a.txt.
Statement identity is a static 150-byte signature comparison, not elaborated comparator type equivalence.
The additional fast-gate output is retained as an extra screening check; its stricter 5,000-line policy is not the v1 package's 10,000-line acceptance policy. Its actual exit/status is recorded verbatim.
That extra screen returned FAIL: three Config files exceed 5,000 lines (all remain below 10,000), its lexical module-header screen flags the vendor rectangle module and the Lake configuration, and it flags the ordinary Lake DSL import. The official Palomar source checker passes. The extra screen reports no forbidden-token, new-axiom, statement or supplied-axiom-output error.
Scanner v7 cannot lex the frozen lakefile.lean name quotations (UNSUPPORTED_SYNTAX). That compatibility result is retained in static-checks.json; the small exact frozen Lake frontend passed a conservative forbidden-token screen, the official source checker, and actual Lake compilation. The proof-source trust scan used scanner v7 unchanged.
NOT RUN for v1 or v1a: nanoda, standalone leanchecker, elaborated comparator, whole-solution export, export-inclusive clean-checkout dry run, 16-job memory simulation. No build was run for the v1a metadata edits.
Default-sandbox acceptance, a completed clean build, 32-GiB compliance, performance improvement and Palomar acceptance are not claimed.
No .lake, build artifacts or dependency caches are included or transferred in this package.
Resource measurements describe single executions rather than performance guarantees.
Internal order identifiers retained inside original machine receipts are historical provenance labels; the self-contained descriptions above state their relevant scope.
