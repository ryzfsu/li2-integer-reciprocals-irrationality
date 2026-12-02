# v13 paper-to-Lean map

This Palomar package contains the verified source snapshot. See the package README for completed checks and pending replays.

This map covers every numbered section and appendix of the published v13
paper, together with its unnumbered closing material. It describes the
construction inherited from release
`f9768a9c1db0f24ef5cef62a5ada4642e6c89524`. This release changes module
organization and certificate checking while retaining the mathematical
construction.

The paper source, publication identity and hashes are frozen in
`RELEASE_NOTES.md`. The TeX section order and labels were read directly from
the v13 source on 2026-11-12. Module and declaration navigation below was
checked against the published Lean archive. A checked declaration name does
not establish an independently audited one-to-one correspondence with every
paper lemma. Entries marked **OPEN** name the remaining correspondence work;
they are not claims that a mathematical obligation is missing from Solution.
Declaration names in the table are navigation labels within the named module,
unless a namespace is explicitly supplied. A module name does not determine
its declarations' Lean namespace.

## Complete section coverage

| Published section or statement | Main Lean modules | Principal declarations / coverage finding |
| --- | --- | --- |
| §1 Introduction | No dedicated module | Historical priority claims, literature survey and exposition are **not formalized**. The mathematical construction introduced here is mapped in later rows. |
| §2 Main theorem, Theorem 2.1 (`thm:main`), and coverage map | `Solution`; `Li2Lean.Statement`; `Li2Lean.L0Endpoints`; `Li2Lean.AllN.ProducerAssembly`; `Li2Lean.AllN.Producers` | Root `li2_inv_irrational`; `li2InvRangeSplit`; `li2_inv_irrational_one`, `li2_inv_irrational_neg_one`; `li2_inv_irrational_of_producers'`, `allNProducers`. The published source archive's root README (distinct from `lean/README.md`) gives the coverage table and `irrational_pi_sq` endpoint ingredient; the source assembly implements the case split. |
| §3 The determinant criterion (`sec:criterion`) | `Li2Lean.Kit.EndpointCriterion`; `Li2Lean.L1` | `ContourKit.endpoint_criterion`; `l1_endpoint_criterion`. Exact integerization, smallness, rational-point nonvanishing and a strict rate gap feed the irrationality conclusion. **OPEN:** line-by-line correspondence between the paper's limsup presentation and all certificate-interface fields. |
| §4 Positive determinant (`sec:p0`), formula `eq:p0det` | `Li2Lean.P0.Source`; `Li2Lean.P0.Integerization`; `Li2Lean.P0.PositiveBaseParam` | `sourceU`, `sourceT`, `sourceA`, `sourceC`, `sourceB`; `p0RationalDeterminant`; the positive family used by the assembly. D15 records the source-diagonal transcription correction. **OPEN:** a complete equation-by-equation source-to-polynomial map. |
| §5 Arithmetic for the positive determinant (`sec:p0-arithmetic`): Mellin identity, formal divisor, pole divisor, prime valuations, moving-prime profile, exceptional primes and PNT limit | `Li2Lean.P0.Source`; `Li2Lean.P0.Integerization*`; `Li2Lean.P0.Pole.CoefficientSpecialization`; `Li2Lean.P0.IntegerizerObligationPlan`; `Li2Lean.P0.IntegerizationPlanRateBridge`; `Li2Lean.AllN.Producers` | `sourceMellinStatement`; `p0_determinant_integerized_of_rows`; `p0_determinant_integerized_two`; `integerizationTableCertificateBundle`; `p0IntegerizerExponent_rate`; `p0Integerizer_producer`, `p0Rate_producer`. **OPEN:** exact helper correspondence for `lem:p0-source-mellin`, `lem:p0-a-divisor`, `lem:p0-pole`, `lem:p0-entry-bounds`, `prop:p0-sharp-arith`. |
| §6 Positive logarithmic energy on an interval (`sec:p0-analytic`): fixed variational problem, affine parameter, finite configurations, cells, tube transfer, frequency cutoff, smoothing and endpoints | `Li2Lean.P0.Config`; `Li2Lean.P0.ConfigData` and its partitions; `Li2Lean.P0.CellBound.Main`; `Li2Lean.P0.TubeTransferAssembly`; `Li2Lean.P0.CoefficientStepMain`; `Li2Lean.P0.CA.Receipt.Receipt`; `Li2Lean.AllN.ProducerAssembly` | `FiniteConfiguration`, `ConfigFinalBound`; `P0PaperAnalyticEstimate`, `P0PositiveEnergyProfile`, `P0PositiveEnergyProfile.chord_estimate`; q2 CA receipt inputs and endpoint certificates. Config contains finite configuration data/geometry; CA contains the directed endpoint checks. D11–D14 record relevant interface and bound differences. **OPEN:** exact lemma map for `lem:p0-smoothing-transfer` and all sub-estimates. |
| §7 Positive bases from 2 to 11 (`sec:positive`) | `Li2Lean.P0.FinalEnvelopeWiring`; `Li2Lean.AllN.Q11EndpointProfileProducer`; `Li2Lean.AllN.P0RateMargin`; `Li2Lean.AllN.ProducerAssembly`; `Li2Lean.AllN.Producers` | `li2_half_irrational_unconditional` for n2; `positiveEndpointCertificate`, `p0_positive_range_of_producers`; `p0RateMargin_producer`. The q2 and q11 endpoint constructions support the positive-range profile. **OPEN:** complete declaration-level map of the tangent-majorant constants. |
| §8 Negative bases −7 through −2 (`sec:negative-middle`, `sec:minus2`) | `Li2Lean.V.VFamily`; `Li2Lean.B3.Producers`; `Li2Lean.B3.H6CertQ2` through `H6CertQ7`; `Li2Lean.AllN.ProducerAssembly`; `Li2Lean.AllN.Producers` | `SignedVEndpointInputs`, `signedVEndpointCertificate`, `signed_v_range_of_producers`, `vInputs_producer`. All six bases are supplied individually, without interpolation across q. |
| §9 Arithmetic for the signed determinant (`sec:v-arithmetic`): denominator, formal divisor, p-unit residue blocks, poles and prime-sum rate | `Li2Lean.B3.Q2Q4RationalIntegerizerAdapters`; `Li2Lean.B3.Q3RationalIntegerizerAdapter`; `Li2Lean.B3.H4RateBudgetBridge`; `Li2Lean.B3.H4PrimeSumMajorantProof`; signed integerizer modules in `Li2Lean.B3` | `qv13PrimeSumRate_of_budget` and fixed-base valuation/rate adapters. D10 records the eventual-rate/all-index-majorant presentation. **OPEN:** exact helper alignment for `lem:v-denom`, `lem:v-formal-divisor`, `prop:v-fixed-arithmetic`; a filename is not a proof of that alignment. |
| §10 Signed logarithmic energy and smoothing (`sec:v-analytic`): path, duality, directed fixed-base bounds, reference densities and all-index smoothing | `Li2Lean.V.EnergyCertI.Consts`; `Li2Lean.V.EnergyCertI.IEnergyEval`; `Li2Lean.V.EnergyCertI.Q2*` through `Q7*`; `Li2Lean.B3.H6CertBridges`; `Li2Lean.B3.H6CertQ2` through `H6CertQ7`; `Li2Lean.B3.SignedSmoothing`; `Li2Lean.B3.S0ActualInterface` | `alphaQ`; base-specific `energy_checks`, `x_field`, `v_field`, `z_field`, `energy`; `h6_numeric_certificates`, `h6_energy_lower`; `vAnalytic_of_b3Prebound`. EnergyCertI checks the exact cell and energy inequalities, then B3 bridges them to signed analytic estimates. D1–D3, D7 and D13 apply. **OPEN:** exact helper map for `lem:v-concavity`, `lem:v-potential-modulus` and the full all-index transfer proof. |
| §11 Seed determinants and eventual nonvanishing (`sec:nonvanishing`): P0 seed, Frobenius blocks, V seeds, signed Frobenius blocks and criterion input | `Li2Lean.P0.SeedLiteral.Factors`; `Li2Lean.P0.SeedLiteral.Agg`; `Li2Lean.P0.SeedLiteral.ActualSourceMatrix`; `Li2Lean.P0.SeedLiteral.ActualP0SeedCertificate`; `Li2Lean.P0.SeedTransport`; `Li2Lean.P0.Nonvanishing`; `Li2Lean.V.SignedVFrobenius`; `Li2Lean.V.SignedVFrobeniusResidue`; `Li2Lean.B3.VActualFrobeniusAssembly`; `Li2Lean.AllN.Producers` | `p0_seed_lu`, `p0_G32_zero_mod83`; `actualSeedMatrix_det_eq_30`, `actualP0SeedMatrix_det_ne_zero`; `p0A2TowerSeed_residue_eq_30`; `signedV_source_nonzero`; `vActualFrobeniusTowerProducer_of_seedBoundary`; `p0Tower_producer`, `vNonvanishing_plan_producer`. SeedLiteral includes finite matrix data and kernel-checked source-row/LU facts. D8–D9 apply. **OPEN:** exact matching of each printed seed row and `lem:p0-eventual-nonzero`, `lem:v-eventual-nonzero` to the full instantiated chain. |
| §12 Hermite–Padé tails (`sec:hp`), `thm:hp-tail`: residues, exact integerization, remainders, coefficient bounds, rates, nonvanishing | `Li2Lean.B4.Residues`; `Li2Lean.B4.ResidueTailAlgebra`; `Li2Lean.B4.ResidueCertificateAllN_M0c`; `Li2Lean.B4.Integerization`; `Li2Lean.B4.HPVpolyIntegrality`; `Li2Lean.B4.HPBetaIdentity`; `Li2Lean.B4.PositiveTailBetaRefined`; `Li2Lean.B4.NegativeContour*`; `Li2Lean.B4.HPDeltaIdentity`; `Li2Lean.AllN.ProducerAssembly`; `Li2Lean.AllN.Producers` | `explicitResidueCertificate_all`, `hpTailCoeff_all`; `hp_exact_integerization`, `hpIntegralForm_of_range`; `hpRR_beta_identity`; `hp_positive_beta_kernel_le_refined`; `hpDelta_identity_at`; `hpIntegerFormL`, `hp_tail_irrational`; `hpIntegral_producer`, `hpNoAdj_producer`, `hpDecayPos_producer`, `hpDecayNeg_producer`. D16 records the refined positive certificate. **OPEN:** complete equation-level map, including exceptional q8–q10 contour producers and every printed cutoff constant. |
| §13 Assembly of the proof | `Li2Lean.AllN.ProducerAssembly`; `Li2Lean.AllN.Producers`; `Solution` | `AllNProducers`, `allNProducers`, `li2_inv_irrational_of_producers`, `li2_inv_irrational_of_producers'`, root `li2_inv_irrational`. The assembly supplies literal-family obligations and covers ±1, positive finite range, signed finite range, and both tails. |
| Appendix A Positive endpoint data (`sec:positive-data`) | `Li2Lean.P0.ActualReference*`; `Li2Lean.P0.CA.*`; `Li2Lean.P0.Q11*`; `Li2Lean.P0.ConfigData` and its partitions | q2 and q11 reference measures and directed bound tables. `CA.Receipt.Receipt` contains `CAAnalyticInputs`; `Q11PenaltyRowsProducer` contains `q11_contour_floor_of_rows`, `q11_penalty_rows_v13`. Q11 frequency/contour checks include the inherited D4–D6 changes. **OPEN:** a table-entry-by-table-entry correspondence to `tab:q2data` and `tab:q11data`. |
| Appendix B Exact signed reference data (`sec:v-reference-data`) | `Li2Lean.V.EnergyCertI.Q2Rows` through `Q7Rows`, corresponding assemblies; `Li2Lean.B3.V13RowFacts`; `Li2Lean.B3.H6CertQ2` through `H6CertQ7` | Base-specific exact row data feed the field, endpoint and energy declarations of §10. **OPEN:** exact printed row ordering versus every Lean row index. |
| Appendix C Exact certificate algorithm (`sec:certificate-algorithm`) | `Li2Lean.V.EnergyCertI.IKit`, `IEnergyEval`, `IFieldEval`; `Li2Lean.P0.CA.*`; `Li2Lean.P0.Q11FrequencyLower.*`; seed/config finite checks | Finite exact arithmetic checks use `decide +kernel` and proved soundness bridges; data come from the author's search/generation scripts. The required mathematical inequalities are certified, with inherited changes D1–D6/D14/D16. The printed external replay algorithm, Python runtime and search completeness are **not formalized as programs**. **OPEN:** instruction-by-instruction algorithm equivalence; no such equivalence is claimed. |
| Use of AI tools (unnumbered) | `formalization.yaml` documents assistance and review | The manuscript's disclosure and current engineering roles are provenance statements, **not formalized theorems**. |
| Declarations: interests, funding, data availability (unnumbered) | No theorem module | **Not formalized**; the data-availability statement describes external artifacts. |
| Bibliography (unnumbered) | Library and source attributions belong in project notices | Historical bibliographic assertions are **not formalized**. No outside Li2 proof is substituted for the author's construction. |

## Certificate-family navigation

The six requested certificate families serve distinct mathematical obligations:

| Family | Paper role | Lean checking route |
| --- | --- | --- |
| EnergyCertI | §10 / Appendix B signed energy and field bounds at q2–q7 | Exact cell/row checks → `H6CertQ*` and `H6CertBridges` → signed smoothing / analytic endpoint inputs. |
| CA | §6–§7 / Appendix A q2 endpoint and frequency/contour bounds | Exact pinned/frequency data and receipt checks → CA analytic inputs → positive endpoint/profile assembly. |
| Q11 | §6–§7 / Appendix A q11 endpoint | Q11 frequency lower bounds, penalty rows and contour certificate → `Q11EndpointProfileProducer`. |
| SeedLiteral | §11 finite P0 seed and source identification | Exact matrix/LU/source-row checks → seed transport → Frobenius nonvanishing producer. |
| Config | §6 finite configurations, cell geometry and quadrature | Exact configuration data and proved cell estimates → uniform determinant/smoothing bounds. The data partitions preserve the inherited declarations. |
| Integerization | §5 and §9 fixed-base arithmetic; §12 HP integer forms | Exact divisibility/valuation and prime-rate proofs → family-specific integerizer obligations. The HP family uses `B4.Integerization`, distinct from the P0 modules. |

External scripts generate or search for the finite rational/integer witnesses;
Lean verifies their exact properties. The correctness of the search is not an
extra assumption in the theorem: successful witnesses must pass the Lean
checks and the mathematical bridges used by the final producers.

## Remaining mapping work and evidence limits

Every section is accounted for at section level. A complete independently
reviewed paper-lemma-to-Lean-declaration bijection is still open, particularly
for the general P0 Mellin/divisor chain, signed fixed-base arithmetic,
all-index smoothing and the full printed numerical tables. The OPEN markers
must remain until source-bound fidelity review resolves those exact mappings;
they must not be replaced by guessed theorem numbers.

The inherited differences and alpha-6 erratum in `RELEASE_NOTES.md`
qualify this map. The verification evidence and its scope are described in
`verification/README.txt`.

Paper concept DOI: https://doi.org/10.5281/zenodo.23296411
Code: https://github.com/ryzfsu/li2-integer-reciprocals-irrationality
Ruiyi Zhang: ryzfsu@gmail.com.
