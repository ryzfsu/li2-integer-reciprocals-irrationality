# Lean formalization

## Paper and contact

- Paper concept DOI: https://doi.org/10.5281/zenodo.23296411
- Code: https://github.com/ryzfsu/li2-integer-reciprocals-irrationality
- Ruiyi Zhang (ryzfsu@gmail.com): https://github.com/ryzfsu

**Palomar v2 package.** The clean build, theorem axiom check, declaration coverage,
stock NanoDa replay (8 worker threads; CPU term divided by four), advisory checker replay, export-level type-fingerprint
comparison and export completed. The exact 16-CPU memory rehearsal remains pending.
The integrated measured cost is `T = 50,903.194172625 s`; see RELEASE_NOTES.md
and verification for the phase receipts.

Ruiyi Zhang · Independent Researcher · ORCID
[0009-0003-3110-8524](https://orcid.org/0009-0003-3110-8524)

This Lean 4 package formalizes Theorem 2.1 of *Irrationality of the
dilogarithm at reciprocals of integers*. It follows the v13 manuscript.

`verification/source-sha256.txt` identifies the source and configuration used
for the recorded build. Its differences from this package are listed in
`verification/package-binding.json`. `SOURCE-SHA256SUMS` covers the actual
shipped sources and editorial files. `SHA256SUMS` covers all package files
except itself.

## Statement

`Solution.lean` supplies the following theorem in the root namespace:

```lean
theorem li2_inv_irrational (n : ℤ) (hn : n ≠ 0) :
    Irrational
      (∑' k : ℕ, ((n : ℝ)⁻¹) ^ (k + 1) /
        ((k : ℝ) + 1) ^ 2)
```

The theorem applies to every nonzero integer `n`, including negative integers
and the endpoints `n = 1` and `n = -1`. The hypothesis `hn` supplies `n ≠ 0`.
Lean casts `n` to `ℝ` before taking the reciprocal. The Lean index `k` starts
at zero, so the paper's positive summation index is `r = k + 1`. The expression
`∑'` denotes the real series defining Li₂(1/n). `Irrational` says its value
is outside the image of the rationals in the reals. The Lean and published
main theorems have the same hypothesis.

`Li2Lean/Statement.lean` also defines `Li2Lean.li2InvValue` for the series.
The public comparison statement spells out the series using Mathlib operations.

## Paper-to-module map

Paths may resolve inside one of the pinned data packages. Paths relative to the
package root are shown with their package prefix where needed. In the table, paths beginning with
`P0/`, `V/`, `B3/`, `B4/` or `AllN/` have the prefix `Li2Lean/`. Wildcards
identify generated module families rather than individual filenames. Names
in the last column are navigation points; their namespaces are stated where
needed. This map covers each numbered section and appendix of the v13
manuscript. It is not a claim that every printed auxiliary assertion is
exported verbatim: the inherited certificate and interface differences are
listed in `RELEASE_NOTES.md`.

## Package layout

The published `palomar` branch contains the main package (`Li2Lean`, 8,721
proof modules) under `lean-v2/`. Nine pinned Lake packages carry the remaining
modules under `lean-v2/packages/<Name>` and are published on
`palomar-data/<Name>`:

| Package | Branch | Pinned commit | Contents |
|---|---|---|---|
| `Li2CertBase` | `palomar-data/Li2CertBase` | pinned commit: see `lean-v2/lake-manifest.json` | shared base modules, `N3IntBridge`, `Q11FourierCross081` |
| `Li2Q11S000`–`Li2Q11S005` | `palomar-data/Li2Q11S000`–`S005` | pinned commit: see `lean-v2/lake-manifest.json` | `P0/Q11CA/Contour/LiteralState082/Family/S00k*` data |
| `Li2Pinned00To15` | `palomar-data/Li2Pinned00To15` | pinned commit: see `lean-v2/lake-manifest.json` | `P0/CA/Pinned/ModelState00`–`15` |
| `Li2Pinned16To31` | `palomar-data/Li2Pinned16To31` | pinned commit: see `lean-v2/lake-manifest.json` | `P0/CA/Pinned/ModelState16`–`31` |

Each dependency commit is recorded in `lean-v2/lake-manifest.json`.

| Published section or lemma | Main source modules | Principal declarations |
|---|---|---|
| §1, introduction and historical discussion | Not formalized | Literature and priority claims are outside the theorem. General mathematical tools enter through Mathlib and the source modules below. |
| §2, main theorem and coverage map | `Li2Lean/Statement.lean`; `Li2Lean/L0Endpoints.lean`; `Challenge.lean`; `Solution.lean` | `Li2Lean.li2InvValue`, `Li2Lean.li2InvRangeSplit`, `Li2Lean.li2_inv_irrational_one`, `Li2Lean.li2_inv_irrational_neg_one`; root theorem `li2_inv_irrational` |
| §3, determinant criterion | `Li2Lean/L1.lean`; `Li2Lean/Kit/EndpointCriterion.lean`; `AllN/ProducerAssembly.lean` | `Li2Lean.l1_endpoint_criterion`; `Li2Lean.AllNAssembly.positiveEndpointCertificate`, `signedVEndpointCertificate` |
| §4, positive determinant and its source formulas | `P0/Source.lean`; `P0/SourceMellin.lean`; `P0/Integerization.lean`; `P0/PencilAlgebra.lean` | `Li2Lean.sourceBeta_int_eq_li2InvValue`, `sourceU`, `sourceA`, `sourceB`, `sourceC`; `Li2Lean.P0.Integerization.p0RationalDeterminant` |
| §5, positive arithmetic, formal divisors, valuations and fixed-base denominator rate | `P0/Integerization*.lean`; `P0/IntegerizationTables.lean`; `P0/IntegerizationActualFeatureWeights.lean`; `AllN/Producers.lean` | `Li2Lean.P0.Integerization.p0_determinant_integerized_of_rows`, `p0RowScale_prod`; `Li2Lean.AllNAssembly.p0Integerizer_producer`, `p0Rate_producer` |
| §6, positive logarithmic energy, finite configurations and uniform smoothing | `P0/Config*.lean`; `P0/TubeExteriorMeasure.lean`; `P0/TubeExteriorBoundary.lean`; `P0/CoefficientStepMain.lean`; `AllN/ProducerAssembly.lean` | `Li2Lean.P0.ConfigData.exactCellCheck_sound`, `exactChainCheck_sound`; `Li2Lean.P0.ConfigRectangleBounds.checkedRows_sound`, `pinnedRow0` and the other row checks; `Li2Lean.AllNAssembly.P0PaperAnalyticEstimate`, `p0PositiveEnergyProfileActual_smoothing` |
| §§6–7, positive endpoint at 2: CA contour, pinned and frequency certificates | `P0/CA/Pinned/`; `P0/CA/Frequency/Data/Rows*.lean`; `P0/CA/Receipt/Checks.lean`; `P0/CA/Receipt/Receipt.lean` | In `Li2Lean.P0.CA.Receipt`: `chainCheck_sound`, `floorCheck_sound`, `endpointCheck_append`, `pinnedPenalty_le`, `frequencyPenalty_le`, `alpha_bound_certificate`, `alpha_bound` |
| §§6–7, positive endpoint at 11: Q11 frequency penalty and contour floor | `P0/Q11FrequencyTable/Rows*.lean`; `P0/Q11FrequencyTable/Aggregator.lean`; `P0/Q11FrequencyLower/Prefix*.lean`; `P0/Q11PenaltyRowsProducer.lean`; `P0/Q11CA/Contour/`; `AllN/Q11EndpointProfileProducer.lean` | In `Li2Lean.P0.Q11Data`: `q11FrequencyRows_length`, `q11FrequencyRows_chain`, `q11FrequencyRows_penalty_le_budget`, `q11_penalty_rows_v13`; `Li2Lean.AllNAssembly.q11_endpoint_of_input` |
| §7, positive bases 2 through 11, endpoint comparison and interpolation | `AllN/P0PositiveEnergyProfile.lean`; `AllN/P0RateMargin.lean`; `AllN/ProducerAssembly.lean`; `AllN/Producers.lean` | In `Li2Lean.AllNAssembly`: `P0PositiveEnergyProfile.chord_estimate`, `p0_positive_range_of_producers`, `p0RateMargin_producer` |
| §8, negative bases -7 through -2, closed separately | `V/SignedEnergy.lean`; `AllN/ProducerAssembly.lean`; `AllN/Producers.lean` | In `Li2Lean.AllNAssembly`: `vFamilyG`, `SignedVEndpointInputs`, `signedVEndpointCertificate`, `signed_v_range_of_producers`, `vInputs_producer` |
| §9, signed arithmetic, residue blocks, outer poles and fixed-base rate | `B3/H4*.lean`; `B3/ActualRationalIntegerizer*.lean`; `B3/Q2Q4RationalIntegerizerAdapters.lean`; `B3/Q3RationalIntegerizerAdapter.lean` | In `Li2Lean.B3`: `v13H4_prime_sum_rate`, `v13ActualRationalIntegerizerH4`; the rational integerizer adapters supply the q-specific denominator and valuation bounds. |
| §10, signed energy identities, directed field bounds and all-m smoothing | `V/EnergyCertI/Consts.lean`; `V/EnergyCertI/IFieldEval.lean`; `V/EnergyCertI/ISoundEval.lean`; `V/EnergyCertI/Q{2..7}F{Arc,Zneg,Vlo,Vhi,X}*.lean`; `B3/V13TotalIdentity.lean`; `B3/V13SmoothedDualityCertificate.lean` | In `Li2Lean.V.EnergyCertI`: `vLogRF_eq`, `vLogRE_eq`, `alphaQ`, `fxUB`, `fvUB`, `fzNegUB`, `fzPosUB`, with the generated field checks; `Li2Lean.B3.v13_chain_cross_eq_rows`, `v13_smoothed_duality_comparison_of_reference_unshifted` |
| §11, positive seed and Frobenius nonvanishing | `P0/SeedLiteral/PackedLU.lean`; `P0/SeedLiteral/AggM1/LU.lean`; `P0/SeedLiteral/ActualSourceRow*.lean`; `P0/Nonvanishing*.lean`; `P0/PencilAlgebra.lean` | In `Li2Lean.P0`: `actualP0SeedMatrix_det_eq_30`, `actualP0SeedMatrix_det_ne_zero`, `p0A2ScaledMatrix_det_residue_of_lucas`, `det_p0ResidueBlockMatrix_83`; `Li2Lean.AllNAssembly.p0Tower_producer` |
| §11, signed seeds and coefficientwise Frobenius nonvanishing | `B3/H3RowRes*ZMod.lean`; `B3/VActualFrobeniusAssembly.lean`; `V/NegativeTwoSeed.lean`; `V/SignedVFrobenius.lean`; `V/SignedVFrobeniusResidue.lean` | `Li2Lean.vTwoSeed_det_zero`; `Li2Lean.AllNAssembly.vNonvanishing_plan_producer`; modular LU/residue certificates and the signed Frobenius assembly supply the six bases. |
| §12, Hermite–Padé tails, residues, exact integerization, estimates and nonvanishing | `B4/Residues.lean`; `B4/Integerization.lean`; `B4/HPIntegralForm.lean`; `B4/PositiveTailBetaRefined.lean`; `B4/NegativeContour*.lean`; `B4/HPNoAdjV13Producer.lean`; `B4/FinalGlue.lean`; `AllN/HP*ProducerAdapters.lean` | `Li2Lean.B4.hp_exact_integerization`, `irrational_of_integer_affine_forms_tendsto_zero`; `Li2Lean.AllNAssembly.hpIntegral_producer`, `hpNoAdj_producer`, `hpDecayPos_producer`, `hpDecayNeg_producer`, `hp_tail_irrational` |
| §13, assembly of the proof | `AllN/ProducerAssembly.lean`; `AllN/Producers.lean`; `Solution.lean` | `Li2Lean.AllNAssembly.allNProducers`, `li2_inv_irrational_of_producers'`; root theorem `li2_inv_irrational` |
| Appendix A, positive endpoint data | `P0/ConfigData.lean` and its module divisions; `P0/ConfigRectangleRows.lean`; `P0/CA/`; `P0/Q11FrequencyTable/`; `P0/Q11CA/` | Exact rational data, chain/row checks and the CA/Q11 declarations above. The Lean grids and some intermediate bounds differ as recorded in `RELEASE_NOTES.md`. |
| Appendix B, exact signed reference data | `V/EnergyCertI/`; `B3/V13ReferenceMeasure.lean`; `B3/V13RowFacts.lean`; `B3/V13ChainEnergy.lean` | Signed q-specific reference data, field checks and reference-energy identities used by §10. |
| Appendix C, exact certificate algorithm | `V/EnergyCertI/IEnergyEval.lean`; `V/EnergyCertI/ISoundEval.lean`; `P0/CA/Receipt/Checks.lean`; `P0/ConfigData.lean`; the generated families above | Rational/interval evaluations and their soundness proofs. Certificate generation is outside Lean; the required certificate predicates are checked inside Lean. |
| Unnumbered AI, declarations and bibliography sections | Not formalized | Authorship, review and publication statements are metadata, not consequences of `li2_inv_irrational`. |

The proof covers the classical endpoints ±1, positive integers 2 through 11,
negative integers -7 through -2, and the Hermite–Padé tails `n ≥ 12` and
`n ≤ -8`. The arithmetic, analytic estimate and nonvanishing input are
assembled for the same polynomial family at each base.

The author's Python search and generation scripts produce the finite rational
and integer data, including interval bounds, residue matrices and table
entries. Lean checks finite certificate predicates with kernel evaluation
(`decide +kernel` for generated concrete checks) and uses proved soundness
lemmas to derive the analytic and algebraic
obligations of the determinant argument.

`Challenge.lean` imports Mathlib and leaves the theorem as an intentional
`sorry` placeholder. `Solution.lean` proves it through
`Li2Lean.AllN.Producers`, independently of the challenge module. The comparator
checks the root declaration `li2_inv_irrational`. The series uses Mathlib
operations directly, so the comparator's `definition_names` list is empty.

## Build and verification

The clean build used a prebuilt Mathlib dependency archive. The project
modules were built from source. The target toolchain is
`leanprover/lean4:v4.35.0-rc4` with Mathlib revision
`25e572b8074098af3f09d4cb2a4231cbdc584534`. Run these commands from the
package root:

```bash
lake exe cache get
lake build
lake env lean SolutionAxioms.lean
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
```

The fresh axiom check reported the following line. See [the axiom receipt](verification/axioms.txt).

```text
'li2_inv_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The comparator command below is documented for reproduction; the package's recorded statement check is an export-level type-fingerprint comparison, and the comparator was not run locally in this pass.

```bash
lake comparator --config comparator.json --inadvisably-no-sandbox
```

The tested source manifest has SHA-256
`49c43ea6ee46a3486cc1287c1fd916d4c27272e35f1616b47f7d795a1668de76`.
The source audit covered all 17,172 project modules reachable from
`Solution`. The 17,174-module union closure adds `SolutionAxioms` and
`Challenge`. The only `sorry` in the scanned source is the deliberate
placeholder in `Challenge.lean`. The audit found no `native_decide` in
project proof code.

| Verification | Receipt or measured field | Status |
| --- | --- | --- |
| Frozen source and static proof marker audit | Both package checksum manifests passed. The tested source manifest matches all retained proof and build inputs. | Verified |
| Clean Lake build and actual axiom output | `verification/producer-build-terminal.json`, `verification/axioms.txt` | Passed |
| Challenge and Solution statement comparison | `verification/statement-identity.json` binds the export-level type-fingerprint comparison in `verification/public-type-comparison.json` | Passed |
| Module memory and 16-CPU memory rehearsal | Per-module peak RssAnon and the whole-build memory peak on 16 CPUs | Pending |
| Complete Solution export | `verification/export-result.json`; 7,840,555,689 raw bytes; 2,793.249 s wall | Passed |
| Generated certificates and declaration verification | `verification/coverage.json`; generator coverage, literal residue audit and every declaration checked on that export | Passed |
| Independent kernel checks | `verification/nanoda4-terminal.json` and `verification/checker1-terminal.json` on the same export SHA-256 | Stock NanoDa (8 worker threads; CPU term divided by four) passed. Lean checker (advisory) passed. |
| Matched v1.1 and v2 performance | Weighted times and v2/v1.1 ratio from the complete Solution closures | Pending |

A memory rehearsal on 16 CPUs with a 32 GiB limit is pending; no memory claim is made. The integrated v2 timing is `T = 50,903.194172625 s`.

## Differences and scope

Version 2 changes certificate checking and kernel representation while preserving the author's construction and theorem statement. The certificate changes are described in `RELEASE_NOTES.md`.

The code is licensed under Apache-2.0. See `LICENSE` and
`LICENSES/Apache-2.0.txt`. Pinned dependencies retain their own licenses.
