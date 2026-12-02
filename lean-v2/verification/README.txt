Verification files

Run sha256sum -c SOURCE-SHA256SUMS and sha256sum -c SHA256SUMS from the
package root. SOURCE-SHA256SUMS lists the shipped sources and editorial
files. SHA256SUMS covers the archive's files except itself.

source-sha256.txt is the verbatim manifest of the tested source tree.
The published layout contains 8,721 modules in the main package and 8,453 modules in nine pinned packages. Their union contains 17,174 project modules, equal to the tested manifest minus 111 unused modules. The unshipped COMPOSITION-SHA256SUMS and seven editorial files with changed hashes are:
NOTICE, PAPER-MAP.md, README-lean-section.md, README.md, RELEASE_NOTES.md,
THIRD_PARTY_NOTICES.md and formalization.yaml. package-binding.json records
these differences and the separate SHA-256 values for original and
packaged copies of the redacted receipts.

build.txt summarizes the clean project build. producer-build-terminal.json
records the build commands and measurements. The commands use tool paths
relative to the toolchain root, and the build used prebuilt Mathlib
dependencies. axioms.txt reproduces the theorem axiom output line.
export.sha256 identifies the raw export. export-result.json,
export-terminal.json, export-policy.json and raw-declaration-census.json
record the export, its measurements and the declaration census.
statement-identity.json binds the export-level type-fingerprint
comparison in public-type-comparison.json. The comparator command is
documented for reproduction. The recorded comparison used exports.
gate.json and package-status.json record package verification status.
nanoda4.txt records the stock NanoDa replay result.

The exporter sampled peak anonymous resident memory of 8,602,140 KiB.
The exporter's recorded total resident-memory maximum was 27,236,824 KiB.
Build CPU timing was measured on a shared host. These figures describe the
recorded runs. The raw export is not distributed.

Declaration coverage, the full stock NanoDa replay (8 worker threads; CPU term divided by four) and the single-threaded Lean
checker replay (advisory) passed on the same export. The exact 16-CPU memory
rehearsal remains pending in the package records. The public receipts retain
boot identifiers, process IDs, start ticks and invocation identifiers as process
provenance.
