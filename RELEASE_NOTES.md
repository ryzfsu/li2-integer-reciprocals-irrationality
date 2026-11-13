# Paper-to-Lean release notes

This document compares the published v13 manuscript, *Irrationality of the
dilogarithm at reciprocals of integers*, with the Lean development frozen at
`f9768a9c1db0f24ef5cef62a5ada4642e6c89524` and its Palomar v1 format port.
The port retains the author's construction, certificate data and mathematical
proof route. Its changes concern Lean module visibility, compatibility with
the module system, declaration-preserving file partitions and package layout.
The inherited differences from the printed intermediate certificates remain
listed below. This document does not itself certify a build or kernel replay.

## Frozen comparison inputs

The published version is Zenodo record **23482367**, version **v2**, dated
2026-10-19, version DOI
[10.5281/zenodo.23482367](https://doi.org/10.5281/zenodo.23482367).
The citation DOI is the concept DOI
[10.5281/zenodo.23296411](https://doi.org/10.5281/zenodo.23296411).
The paper PDF is unchanged from the v13 manuscript export. The record also
contains the Lean formalization; this does not make its historical verification
receipts receipts for the new format port.

The following SHA-256 values were recomputed on 2026-11-12 from retained local
publication assets and the retained publication-result JSON. The DOI and record
fields were read from that JSON and checked against the published archive's
README. This is an authentication of the retained publication copies; no fresh
download or live Zenodo validation is claimed.

| Input | SHA-256 |
| --- | --- |
| Published source archive `li2-integer-reciprocals-irrationality-v2.tar.gz` | `5ea98fcdbf04f01c3e94c3d267907b80f0241110c7dd1f6a83388b3fb593dea2` |
| Published archive `source/main.tex`, identical to v13 `source/main.tex` | `44eceac2f4a5f8c8b2305ef74e1967aafa9f42cdd70652108df40cdfe47e81ea` |
| Published PDF `li2-integer-reciprocals-irrationality-v2.pdf`, identical to v13 `build/paper.pdf` | `29483760da63387fd7a09fe87ed30a63fca11abd4fa82c2fa1f526a76548748f` |
| Published Lean archive `li2-integer-reciprocals-irrationality-v2-lean.tar.gz` | `3fd72eff92ec168d0d26cae5ece1e4ecc961ed296302210c353d971b2fab97fa` |
| Complete v13 reproduction archive `paper-v13.tar.gz` | `898cc84f645ff2058390bbb5b1b75d7db4d2fd0fbb9df328639044ca8a92bfc3` |
| Retained publication-result record `zlean_published.json` | `66b3d8f3e982ef8ba569b118aee33a0b10586594821d2ba1117ecc3ee19d83ab` |

The reproduction archive and published source archive are distinct artifacts.
Their hashes must not be substituted for one another. The record JSON is a
retained publication receipt, not a claimed byte-for-byte current API response.
The current package source hash belongs in `SOURCE-SHA256SUMS`; the exact
v1 snapshot tested remains in `verification/source-sha256.txt`. The v1a
revision changes metadata only; `verification/METADATA-ONLY-v1a.txt` explains
the delta and preserves the original meaning of all v1 runtime receipts.

The release's `lean-toolchain` specifies `leanprover/lean4:v4.35.0-rc4`
(file SHA-256
`8f89aa44fccdb1a0b6cc768c7c9f54b94cd40e47a08d582f82d1235f13075cf7`).
Its Mathlib revision is
`25e572b8074098af3f09d4cb2a4231cbdc584534`; the release
`lake-manifest.json` SHA-256 is
`4ff4603ab2d8b700dc530cbd4dd9f4354fbc5c6124eba8f5fdd0f91ea98a112a`.
These are inherited comparison inputs, not an assertion that a subsequently
edited package manifest has that same file hash.

## Main-statement identity

The published statement is Theorem 2.1 (`thm:main`, `main.tex:97-103`):
for every nonzero integer `n`, `Li₂(1/n)` is irrational. The paper defines
`Li₂(z) = ∑_{r≥1} z^r/r²` for `|z| ≤ 1` immediately before the theorem.

```lean
theorem li2_inv_irrational (n : ℤ) (hn : n ≠ 0) :
    Irrational
      (∑' k : ℕ, ((n : ℝ)⁻¹) ^ (k + 1) /
        ((k : ℝ) + 1) ^ 2)
```

| Published statement | Lean representation | Identity finding |
| --- | --- | --- |
| Every integer `n ≠ 0` | `(n : ℤ) (hn : n ≠ 0)` | Same domain and sole hypothesis; no extra positivity or size assumption. |
| Reciprocal `1/n` | `((n : ℝ)⁻¹)` | The integer is cast to the reals before inversion. For nonzero integer `n`, its reciprocal is in the paper's domain `|z| ≤ 1`. |
| Series index `r ≥ 1` | `k : ℕ`, with exponent `k + 1` and denominator `((k : ℝ) + 1)^2` | Index shift `r = k + 1`; the zero-index term is the paper's first term. |
| Irrationality of the real series value | `Irrational (∑' k : ℕ, ...)` | Same conclusion. `tsum` is Lean's infinite-sum representation; no convergence hypothesis is added to the public theorem. |
| All nonzero integers, including `±1` | Final assembly uses endpoint evaluations, positive P0, signed V and HP tails | Same coverage. The positive `n = 2` case is an internal separately assembled P0 result. |

This table records a direct source comparison. The recorded comparison of
`li2_inv_irrational` in `verification/statement-identity.json` is a static
150-byte signature comparison between `Challenge` and `Solution`. Elaborated
comparator type equivalence and full independent-kernel replay were NOT RUN
locally for v1; the receipt does not establish those separate gates. The
declaration is at the root namespace in each environment. `Solution.lean` does not import `Challenge.lean`.
The deliberate challenge placeholder is not part of the solution proof.

## Classification of differences

**Representation.** Lean uses integer, rational, real and complex types,
zero-based finite indices, polynomials, matrices, measures and explicit limit
statements in place of paper notation. Finite certificate tables are encoded
as exact data with proved checks. Auxiliary rate or smoothing records name
obligations on the literal determinant families; the final producer assembly
supplies them. Module headers, public imports, exposed interfaces and the
ConfigData partitions are format engineering, not new numerical certificates.

**Proof route.** The proof retains the author's determinant criterion,
positive P0 construction, signed V construction, fixed-base integerization,
Frobenius nonvanishing and three-form Hermite–Padé tails. Some intermediate
certificates and finite linear algebra checks differ from the paper's printed
presentation. The following ledger is inherited from the release's
`RELEASE_NOTES.md`; its descriptions of equivalence are the release's reported
comparison, not a new independent proof of every helper equivalence.
`PAPER-MAP.md` distinguishes checked source navigation from unresolved exact
lemma correspondence.

| ID | Paper intermediate result | Lean form and reason | Class |
| --- | --- | --- | --- |
| D1 | Dq energy, degree-420 series and geometric tail (`certificate-algorithm.tex:117-121`) | `V/EnergyCertI/IEnergyEval`, `B3/DEdBridge`: degree 50 and alternating remainder; a different checked enclosure for the required energy bound. | Proof route / quantitative |
| D2 | Circle cells `z = (3/5) exp(iπt)` | `V/EnergyCert/FieldEval`, `B3/V13ArcCell`: rational quarter parameters and re-gridding. | Representation / proof route |
| D3 | One enclosure for `log(3/5)` | Separate `vLogRF` and `vLogRE` chains. | Representation |
| D4 | q11 frequency penalty on 16,384 equal cells, floor `1217/200` | Prefix rows with three-piece splits and 44 tail cells; checked penalty mass `437939106871569/409600000000000`. | Proof route / quantitative |
| D5 | q11 printed contour nodes and Fourier constants | `P0/Q11CA/Contour/Q11GammaContourCertificate`: reflection, Taylor bound and checked 48-entry table. | Proof route |
| D6 | q11 BTab entry at index 47 | `P0/Q11CA/Contour/Q11BTab`: corrected generated datum with a check. | Quantitative / transcription |
| D7 | q6 bound `3.26092`, margin `0.15632` (`v-analytic.tex:366`) | `V/EnergyCertI/Consts`: lower bound `3.26091`, margin `0.15631`; both remain sufficient. | Quantitative / paper erratum |
| D8 | Printed seed residues (`nonvanishing.tex:170-198`) | `B3/H3RowResidueZMod` and base-specific modules: modular LU certificates and inverse Vandermonde. | Proof route |
| D9 | Symbolic Frobenius sign ε (`nonvanishing.tex:248-252`) | `B3/VScaledConstantUnit`, `B3/VActualFrobeniusAssembly` retain the symbolic sign. | Faithful representation |
| D10 | H4 limsup arithmetic rate with PNT error (`v-arithmetic.tex:353-421`) | `B3/H4RateBudgetBridge`, `B3/H4PrimeSumMajorantProof`: eventual rate and an all-index majorant. | Representation / proof route |
| D11 | P0 uniform determinant bound (`eq:p0-q-uniform-det`) | `AllN/ProducerAssembly`: `P0PaperAnalyticEstimate`. | Faithful interface |
| D12 | Coefficient comparison through `E_m(∞)` and finite-H bounds | `P0/CoefficientStepMain`: direct use of `E_m(∞)`. | Faithful proof organization |
| D13 | Signed S0 transfer and `phiMax` | `B3/S0ActualInterface`: corrected dependence of `phiMax` on the index. | Representation / corrected interface |
| D14 | P0 reference qLog lower bound `-0.438334707` | `P0/CA/Receipt/Receipt`: weaker `-11/25`; available slack absorbs the loss. | Quantitative |
| D15 | P0 source diagonal formula | `P0/Source`: corrected `p0BQQ` transcription and regression check. | Transcription correction |
| D16 | Positive HP-tail beta certificate | `AllN/Producers`, `B4/PositiveTailBetaRefined`: refined `M = 154/1000`, rate `0.99241` at q12. | Proof route / quantitative |

Paths in this table are relative to `Li2Lean/` and denote `.lean` modules.
D7 is a correction to the paper, not a v1 format change. In particular the
printed alpha-6 bound `3.26092` must read `3.26091`, and its margin `0.15632`
must read `0.15631`.

**Kernel portability inherited from the release.** The release also rewrote
the proofs of `Li2Lean.B3.q2_determinant_good`,
`Li2Lean.B3.q2_seed_residue_det_eq_four` and `Li2Lean.vTwoSeed_det_zero`
without changing their statements, to avoid symbolic determinant reduction
that exhausted nanoda resources. The first two expose explicit matrix data
before reduction; the third uses a checked LU factorization modulo 11. These
pre-date the format port. Historical per-declaration timing claims are not
performance claims for v1.

**Quantitative scope.** The formal public theorem asserts irrationality only.
It does not assert that every displayed decimal, printed table layout or
ancillary replay transcript is reproduced verbatim. Intermediate constants
and subdivisions may differ as listed above; the final obligations still
require strict separation of the matching analytic and arithmetic rates.
No speed improvement is claimed for v1.

## Certificates and scope limits

The numerical certificates originate in the author's own construction and
search/generation scripts. External search produces candidate finite data;
Lean checks the exact rational/integer data and their inequalities using
`decide +kernel` and proved arithmetic/analytic bridges. An outside search or
Python replay is not itself accepted as an axiom. The format port does not
introduce a new search or replace the construction with another Li2 project.

The formalization covers the main all-n theorem and its assembled proof.
Historical discussion, bibliography, AI-use and declarations text are not
formal mathematical claims of the package. The ancillary search program,
its optimality or completeness, Python's interval implementation, the TeX
typesetter, and every printed numeral are not independently formalized as
software. Appendix C's required inequalities have Lean certificates, but
the paper's precise replay algorithm is not proved equivalent instruction
by instruction to the Lean implementation. The complete section map and
remaining exact helper correspondences are listed in `PAPER-MAP.md`.

The full solution closure was **not replayed locally through both independent
kernels for this v1 format port**. Historical release checks apply to their
recorded input snapshots. Current build, axiom, statement and any export
receipts must identify the exact packaged sources in `verification/`.
Palomar validation, sandbox acceptance and registration are separate results;
none is asserted by these notes.
