# Paper-to-Lean release notes

## Package status

The recorded clean build, theorem axiom check, declaration coverage, whole-export
stock NanoDa replay (8 worker threads; CPU term divided by four), advisory checker replay, export-level type-fingerprint comparison
and export completed. The exact 16-CPU memory rehearsal remains pending. The
integrated measured cost for this release is `T = 50,903.194172625 s`; matched v1.1
measurements are still pending.

This document compares the published v13 manuscript, *Irrationality of the
dilogarithm at reciprocals of integers*, with the historical published Lean
baseline at `f9768a9c1db0f24ef5cef62a5ada4642e6c89524` and this Palomar
release. The tested source and configuration are identified by
`verification/source-sha256.txt` (SHA-256
`49c43ea6ee46a3486cc1287c1fd916d4c27272e35f1616b47f7d795a1668de76`).
This release retains the author's construction and certificate data while
changing how selected certificates are represented and checked in Lean.
The inherited differences from the printed intermediate certificates are
listed below.

## Frozen comparison inputs

The paper's concept DOI is [10.5281/zenodo.23296411](https://doi.org/10.5281/zenodo.23296411).
The published PDF matches the v13 manuscript export. The publication also
contains the historical Lean formalization. This package records its
own verification evidence.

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
snapshot tested belongs in `verification/source-sha256.txt`.

The release's `lean-toolchain` specifies `leanprover/lean4:v4.35.0-rc4`
(file SHA-256
`8f89aa44fccdb1a0b6cc768c7c9f54b94cd40e47a08d582f82d1235f13075cf7`).
Its Mathlib revision is
`25e572b8074098af3f09d4cb2a4231cbdc584534`; the release
`lake-manifest.json` SHA-256 is
`4ff4603ab2d8b700dc530cbd4dd9f4354fbc5c6124eba8f5fdd0f91ea98a112a`.
Both values match the corresponding files shipped in this package.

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

The table compares the printed statement with the Lean source signature.
The declaration lives in the root namespace in both module environments.
The exported Challenge and Solution types of `li2_inv_irrational` have
the same fingerprint, as recorded in `verification/statement-identity.json`
and `verification/public-type-comparison.json`. The comparison was performed
on the exports. The comparator command is documented for reproduction.

## Classification of differences

**Representation.** Lean uses integer, rational, real and complex types,
zero-based finite indices, polynomials, matrices, measures and explicit limit
statements in place of paper notation. Finite certificate tables are encoded
as exact data with proved checks. Auxiliary rate or smoothing records name
obligations on the literal determinant families; the final producer assembly
supplies them. Module headers, public imports, exposed interfaces and the
ConfigData partitions retain the underlying certificate data.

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
| D2 | Circle cells `z = (3/5) exp(iπt)` | `V/EnergyCert/FieldEval`, `B3/V13ArcCell` (paths as in the published release): rational quarter parameters and re-gridding. | Representation / proof route |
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
| D13 | Signed S0 transfer and `phiMax` | `B3/S0ActualInterface` (paths as in the published release): corrected dependence of `phiMax` on the index. | Representation / corrected interface |
| D14 | P0 reference qLog lower bound `-0.438334707` | `P0/CA/Receipt/Receipt`: weaker `-11/25`; available slack absorbs the loss. | Quantitative |
| D15 | P0 source diagonal formula | `P0/Source`: corrected `p0BQQ` transcription and regression check. | Transcription correction |
| D16 | Positive HP-tail beta certificate | `AllN/Producers`, `B4/PositiveTailBetaRefined`: refined `M = 154/1000`, rate `0.99241` at q12. | Proof route / quantitative |

Paths in this table are relative to `Li2Lean/` and denote `.lean` modules.
D7 records the paper's alpha-6 erratum. The printed alpha-6 bound `3.26092` must read `3.26091`, and its margin `0.15632`
must read `0.15631`.

**Kernel portability inherited from the release.** The release also rewrote
the proofs of `Li2Lean.B3.q2_determinant_good`,
`Li2Lean.B3.q2_seed_residue_det_eq_four` and `Li2Lean.vTwoSeed_det_zero`
without changing their statements, to avoid symbolic determinant reduction
that exhausted nanoda resources. The first two expose explicit matrix data
before reduction; the third uses a checked LU factorization modulo 11. These
changes predate this package. The table below reports only measurements of the
identified package inputs.

**Quantitative scope.** The formal public theorem asserts irrationality only.
It does not assert that every displayed decimal, printed table layout or
ancillary replay transcript is reproduced verbatim. Intermediate constants
and subdivisions may differ as listed above; the final obligations still
require strict separation of the matching analytic and arithmetic rates.
Matched v1.1 and v2 measurements remain pending.

## Certificates and scope limits

The numerical certificates originate in the author's own construction and
search/generation scripts. External search produces finite numerical data;
Lean checks the exact rational/integer data and their inequalities using
`decide +kernel` and proved arithmetic/analytic bridges. An outside search or
Python replay generates inputs for the certificate checks. Version 2
uses the author's existing search and proof construction.

The formalization covers the main all-n theorem and its assembled proof.
Historical discussion, bibliography, AI-use and declarations text are not
formal mathematical claims of the package. The ancillary search program,
its optimality or completeness, Python's interval implementation, the TeX
typesetter, and every printed numeral are not independently formalized as
software. Appendix C's required inequalities have Lean certificates, but
the paper's precise replay algorithm is not proved equivalent instruction
by instruction to the Lean implementation. The complete section map and
remaining exact helper correspondences are listed in `PAPER-MAP.md`.

## Changes in v2

Version 2 changes certificate checking and kernel representation. Selected
certificate integers use an odd factor and a power of two, with proved
arithmetic bridges preserving their values. The package retains the author's
construction, certificate data and public theorem statement.

The union of the `Solution`, `SolutionAxioms` and `Challenge` import
closures contains 17,174 project modules.

### Matched full-closure measurements

Each row refers to a complete Solution closure with its own frozen source
manifest and export SHA-256. Stock NanoDa and leanchecker consume the same export
within each row. The weighted time in seconds is
`T = build CPU seconds / 16 + NanoDa CPU seconds / 4 + leanchecker CPU seconds + export wall seconds`.

| Package | Build CPU (s) | NanoDa CPU (s) | leanchecker CPU (s) | Export wall (s) | Weighted T (s) |
| --- | ---: | ---: | ---: | ---: | ---: |
| v1.1 | Pending | Pending | Pending | Pending | Pending |
| v2 | 191,414.455 | 42,045.920 | 25,635.062 | 2,793.249 | 50,903.194 |

The standalone v1.1 advisory checker replay of the packaged dd04 export completed
in 85,506.838 CPU seconds. That receipt covers the advisory checker phase on the
v1.1 export identified by SHA-256
`72bb5978894194ed964f441cf722954ec61e78835c359686fc94dbaeb15f5b95`.
The matched v1.1 measurements and the v2/v1.1 ratio remain pending. The exact
P16 memory rehearsal is recorded separately in `verification/gate.json`.

Paper concept DOI: https://doi.org/10.5281/zenodo.23296411
Code: https://github.com/ryzfsu/li2-integer-reciprocals-irrationality
Ruiyi Zhang: ryzfsu@gmail.com.
