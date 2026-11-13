# Irrationality of the dilogarithm at reciprocals of integers

Ruiyi Zhang · Independent Researcher · ORCID
[0009-0003-3110-8524](https://orcid.org/0009-0003-3110-8524)

We prove that Li2(1/n) is irrational for every nonzero integer n.
The proof combines a determinant criterion with exact fixed-base
integerization, logarithmic-potential estimates, Frobenius nonvanishing, and a
three-form Hermite-Pade construction. The finite positive range is treated
by a common variational problem and two endpoint certificates; the negative
middle range is handled by signed contour integrals at the six bases
-2,...,-7; the two remaining tails follow from an explicit
Hermite-Pade estimate. Every numerical constant used in the argument is
given as a rational bound or an explicitly directed interval.

This project formalizes the paper's main theorem in Lean 4 with Mathlib.

The concept DOI is
[10.5281/zenodo.23296411](https://doi.org/10.5281/zenodo.23296411); the published
version used here is Zenodo v2,
[10.5281/zenodo.23482367](https://doi.org/10.5281/zenodo.23482367), containing
the v13 manuscript. These publication identifiers and the retained published
PDF are documented by the historical release records; this package does not
claim a new live Zenodo authentication. All commands below run from the package
root.

Saved verification outputs refer to the exact tested snapshot recorded in
`verification/source-sha256.txt`. `SOURCE-SHA256SUMS` covers the current package
sources and metadata; `SHA256SUMS` covers all package files except itself.
Historical release receipts establish facts about their recorded input, not
about a later format port. The v1 build, actual axiom output and static
statement-identity results are retained in `verification/` with their original
tested source and configuration hashes. This v1a revision changes metadata
only; `verification/METADATA-ONLY-v1a.txt` records the difference from tested
v1. The old receipts have not been rerun or relabeled as v1a results.

## Statement

`Solution.lean` supplies the following theorem in the root namespace:

```lean
theorem li2_inv_irrational (n : ℤ) (hn : n ≠ 0) :
    Irrational
      (∑' k : ℕ, ((n : ℝ)⁻¹) ^ (k + 1) /
        ((k : ℝ) + 1) ^ 2)
```

The parameter `n` is an integer, and `hn` is the sole hypothesis: `n` is
nonzero. The cast `(n : ℝ)` takes its reciprocal in the real numbers, so the
inverse is not an integer inverse. Lean's index `k : ℕ` starts at zero;
the paper's summation index is `r = k + 1`. Thus `∑'` is the real infinite
sum defining `Li₂(1/n)`, and `Irrational` means that this real number is not
the image of any rational number. Negative bases and the two endpoints
`n = 1` and `n = -1` are included. It adds no hypothesis to the published
main theorem.

`Li2Lean/Statement.lean` also defines `Li2Lean.li2InvValue` for this series.
The public comparison statement writes the series out, so the challenge does
not depend on a project-specific definition or a convention about a separate
dilogarithm function.

## Paper-to-module map

Paths are relative to the package root. In the table, paths beginning with
`P0/`, `V/`, `B3/`, `B4/` or `AllN/` have the prefix `Li2Lean/`. Wildcards
identify generated module families rather than individual filenames. Names
in the last column are navigation points; their namespaces are stated where
needed. This map covers each numbered section and appendix of the v13
manuscript. It is not a claim that every printed auxiliary assertion is
exported verbatim: the inherited certificate and interface differences are
listed in `RELEASE_NOTES.md`.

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
| §11, positive seed and Frobenius nonvanishing | `P0/SeedLiteral/Row*.lean`; `P0/SeedLiteral/ActualSourceRow*.lean`; `P0/SeedLiteral/ActualP0SeedCertificate.lean`; `P0/Nonvanishing*.lean`; `P0/PencilAlgebra.lean` | In `Li2Lean.P0`: `actualP0SeedMatrix_det_eq_30`, `actualP0SeedMatrix_det_ne_zero`, `p0A2ScaledMatrix_det_residue_of_lucas`, `det_p0ResidueBlockMatrix_83`; `Li2Lean.AllNAssembly.p0Tower_producer` |
| §11, signed seeds and coefficientwise Frobenius nonvanishing | `B3/H3RowRes*ZMod.lean`; `B3/VActualFrobeniusAssembly.lean`; `V/NegativeTwoSeed.lean`; `V/SignedVFrobenius.lean`; `V/SignedVFrobeniusResidue.lean` | `Li2Lean.vTwoSeed_det_zero`; `Li2Lean.AllNAssembly.vNonvanishing_plan_producer`; modular LU/residue certificates and the signed Frobenius assembly supply the six bases. |
| §12, Hermite–Padé tails, residues, exact integerization, estimates and nonvanishing | `B4/Residues.lean`; `B4/Integerization.lean`; `B4/HPIntegralForm.lean`; `B4/PositiveTailBetaRefined.lean`; `B4/NegativeContour*.lean`; `B4/HPNoAdjV13Producer.lean`; `B4/FinalGlue.lean`; `AllN/HP*ProducerAdapters.lean` | `Li2Lean.B4.hp_exact_integerization`, `irrational_of_integer_affine_forms_tendsto_zero`; `Li2Lean.AllNAssembly.hpIntegral_producer`, `hpNoAdj_producer`, `hpDecayPos_producer`, `hpDecayNeg_producer`, `hp_tail_irrational` |
| §13, assembly of the proof | `AllN/ProducerAssembly.lean`; `AllN/Producers.lean`; `Solution.lean` | `Li2Lean.AllNAssembly.allNProducers`, `li2_inv_irrational_of_producers'`; root theorem `li2_inv_irrational` |
| Appendix A, positive endpoint data | `P0/ConfigData.lean` and its format-port shards; `P0/ConfigRectangleRows.lean`; `P0/CA/`; `P0/Q11FrequencyTable/`; `P0/Q11CA/` | Exact rational data, chain/row checks and the CA/Q11 declarations above. The Lean grids and some intermediate bounds differ as recorded in `RELEASE_NOTES.md`. |
| Appendix B, exact signed reference data | `V/EnergyCertI/`; `B3/V13ReferenceMeasure.lean`; `B3/V13RowFacts.lean`; `B3/V13ChainEnergy.lean` | Signed q-specific reference data, field checks and reference-energy identities used by §10. |
| Appendix C, exact certificate algorithm | `V/EnergyCertI/IEnergyEval.lean`; `V/EnergyCertI/ISoundEval.lean`; `P0/CA/Receipt/Checks.lean`; `P0/ConfigData.lean`; the generated families above | Rational/interval evaluations and their soundness proofs. Certificate generation is outside Lean; the required certificate predicates are checked inside Lean. |
| Unnumbered AI, declarations and bibliography sections | Not formalized | Authorship, review and publication statements are metadata, not consequences of `li2_inv_irrational`. |

The proof covers the classical endpoints ±1, positive integers 2 through 11,
negative integers -7 through -2, and the Hermite–Padé tails `n ≥ 12` and
`n ≤ -8`. The arithmetic, analytic estimate and nonvanishing input are
assembled for the same polynomial family at each base.

The numerical certificates come from the author's own search and generation
scripts, including Python scripts. No code or certificate construction from
external Li2 formalizations is used; the author's own prior n = 2 development
is reused. Generation chooses rational tables,
subdivisions, residue matrices and interval bounds outside Lean. In Lean,
the generated concrete predicates are evaluated with `decide +kernel`, and
proved soundness lemmas convert those checks into the analytic or algebraic
facts needed by the proof. The external search is not an additional axiom or
a trusted numerical oracle. The formal checks certify the supplied data and
bounds, not the external optimizer or the claim that it found an optimal
certificate. This format port reuses the release's certificate data. The
current build and verification workflow runs on Colab; the original
certificates' generation hardware is not asserted here. Ordinary proof
tactics and symbolic arguments complete the remaining proof;
`native_decide` is not used.

`Challenge.lean` is the small comparison statement and imports Mathlib only.
Its deliberate `sorry` placeholder is separate from the solution proof.
`Solution.lean` imports the assembly module `Li2Lean.AllN.Producers` and proves
the same proposition without importing `Challenge.lean`. The comparator names
the root declaration `li2_inv_irrational`. Its `definition_names` list is empty
because the theorem writes out the series using Mathlib operations and has
no extra project-specific fixed definition to compare.

## Build and verification

The toolchain is `leanprover/lean4:v4.35.0-rc4`. The committed
`lake-manifest.json` pins Mathlib to
`25e572b8074098af3f09d4cb2a4231cbdc584534`.
With Elan and Git installed:

```bash
lake exe cache get
lake build
lake env lean SolutionAxioms.lean
```

The default library includes the proof submodules, `Challenge`, `Solution`
and `SolutionAxioms`.
`SolutionAxioms.lean` imports only the solution interface and prints its main
theorem's dependencies. The expected output is:

```text
'li2_inv_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The tested v1 build and axiom receipts are retained in `verification/build.txt`
and `verification/axioms.txt`. The supplied build reused the successful
canonical master project build cache and prebuilt dependencies, rebuilding
the changed frontend modules. It is a cache-reusing closure check. The
separate clean rebuild was still running when the receipts were frozen;
no completed clean-build result is claimed. The displayed axiom output is the
reproduction criterion; `verification/axioms.txt` preserves the actual v1
command output.
The intentional challenge placeholder is excluded from the solution closure;
the permitted axiom set for that closure is exactly the three standard axioms
listed above, with no `sorryAx` or native-evaluation axiom.

Lean 4.35.0-rc4 includes the comparator interface:

```bash
lake comparator --config comparator.json --inadvisably-no-sandbox
sha256sum -c SHA256SUMS
```

The configuration enables nanoda and the Lean kernel, in sequence, and checks
that the challenge and solution declarations have identical types. The
command shown explicitly disables the comparator sandbox; acceptance under
the default sandbox is not claimed. This is a reproduction command, not a
saved successful comparator result. No full kernel replay has been run locally
for this v1 format port: neither complete nanoda acceptance nor complete
standalone Lean-kernel acceptance of the port is claimed. Palomar's full replay
and its resource measurements remain separate checks. Historical acceptance
of the unported release and isolated module checks do not fill this gap.

`verification/README.txt` identifies the saved checks, inputs and flags.
Resource measurements describe individual executions, not performance
guarantees. No Palomar pass, registration or runtime improvement is claimed
by this README.

## Differences and scope

This v1 candidate is a format-only port of release
`f9768a9c1db0f24ef5cef62a5ada4642e6c89524`. It adapts module headers,
imports, public visibility and cross-module defining equations, partitions
the oversized ConfigData source at declaration boundaries, and supplies the
Palomar package metadata. It retains the release's main theorem, the author's
v13 construction, certificate data and mathematical proof route. The format
port does not incorporate the separate speed-optimization campaign.

`RELEASE_NOTES.md` compares the published paper, the inherited release and
this port. The release already contains sixteen documented certificate or
interface differences from the printed v13 proof. These include different
grids and series truncations, a weaker P0 qLog bound absorbed by the available
slack, corrected generated/transcribed data, and the refined positive tail
certificate. The printed alpha-6 lower bound `3.26092` and margin `0.15632`
are corrected to `3.26091` and `0.15631` in the Lean certificates. A
format-only port does not erase those inherited differences or certify every
printed numerical value verbatim.

The theorem certifies irrationality of the displayed real series. It does
not certify historical claims, external search software, optimization
quality, the manuscript's typography, or publication and licensing metadata.
No external peer review is claimed. Exact-tree build, axiom and statement
identity results must be assessed from their receipts; the full kernel and
Palomar checks have the limits stated above.

The code is licensed under Apache-2.0; see `LICENSE` and
`LICENSES/Apache-2.0.txt`. Pinned dependencies retain their own licenses.
