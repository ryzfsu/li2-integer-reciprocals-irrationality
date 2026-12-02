/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

public import Li2Lean.AllN.Q11QLogConcreteBounds
public import Li2Lean.P0.Q11ContourSelfEnergyEnclosure
public import Li2Lean.P0.Q11ContourTail
public import Li2Lean.P0.ConfigContourFormula
public import Li2Lean.P0.ConfigFejerLog
public import Li2Lean.P0.ActualReferenceQLogEnclosure
public import Li2Lean.P0.ActualReferenceQLogOutsideBridge
public import Li2Lean.P0.ActualReferencePinnedSemantics
public import Li2Lean.AllN.Q11QLogRemainingBoundsSplit.Fourier

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

open MeasureTheory Set Filter
open scoped BigOperators Interval ENNReal

namespace Li2Lean.P0.Q11Data

noncomputable section

open Li2Lean.P0.ConfigContourReference
open Li2Lean.P0.ConfigContourKernel
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigContourFormula
open Li2Lean.P0.ConfigFejerLog
open Li2Lean.P0.ConfigInteriorContourPotential
open Li2Lean.P0.PinnedRow1ClosedForm
open Li2Lean.P0.ActualReferenceQLogOutside
open Li2Lean.P0.ActualReferenceQLogOutsideBridge
open Li2Lean.P0.ActualReferenceQLogEnclosure
open Li2Lean.P0.ActualReferenceQLogFormula
open Li2Lean.P0.ActualReferencePinnedData
open Li2Lean.P0.ActualReferencePinnedSemantics
open Li2Lean.P0.Q11QLogEnvelopeProducer

local instance qlogSplitPinnedAnalyticFinite1 : IsFiniteMeasure q11PinnedReferenceMeasure :=
  ⟨by rw [q11PinnedReferenceMeasure_mass]; exact ENNReal.ofReal_lt_top⟩

local instance qlogSplitPinnedAnalyticFinite2 : IsFiniteMeasure q11FrequencyReferenceMeasure :=
  ⟨by rw [q11FrequencyReferenceMeasure_univ]; exact ENNReal.one_lt_top⟩

local instance qlogSplitPinnedAnalyticFinite3 : IsFiniteMeasure q11ContourParamMeasure :=
  ⟨by rw [q11ContourParamMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-! ## 4. `lowerPinnedContour` (`q11Eκν`) and `lowerContourPinned` (`q11Eνκ`) -/

theorem q11ContourLogPolynomial_pair (a b : ℂ) (p : ℕ → ℝ)
    (hp : ∀ n, a ^ n + b ^ n = (p n : ℂ)) :
    q11ContourLogPolynomial ((starRingEnd ℂ) a) +
        q11ContourLogPolynomial ((starRingEnd ℂ) b) =
      ∑ n ∈ Finset.range 49, q11ContourMoment n * (p n / (n : ℝ)) := by
  unfold q11ContourLogPolynomial
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add, CA.Pinned.fejerLogPolynomial_pair_re a b p hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  unfold q11ContourMoment
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem q11ContourPotential_inside (x : ℝ)
    (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    q11ContourPotential (x : ℂ) =
      q11ContourMass * Real.log contourScale -
        q11ContourLogPolynomial ((starRingEnd ℂ) (pinnedRootPlus x)) -
        q11ContourLogPolynomial ((starRingEnd ℂ) (pinnedRootMinus x)) := by
  have hr1 := pinnedRootPlus_norm_lt_one hx0 hx2
  have hr2 := pinnedRootMinus_norm_lt_one hx0 hx2
  have h1 : ‖(starRingEnd ℂ) (pinnedRootPlus x)‖ < 1 := by
    simpa only [Complex.norm_conj] using hr1
  have h2 : ‖(starRingEnd ℂ) (pinnedRootMinus x)‖ < 1 := by
    simpa only [Complex.norm_conj] using hr2
  have hconst : IntervalIntegrable
      (fun v : ℝ => q11ContourDensity v * Real.log contourScale)
      volume 0 (2 * Real.pi) :=
    (continuous_q11ContourDensity.mul continuous_const).intervalIntegrable _ _
  have hterm1 : IntervalIntegrable
      (fun v : ℝ => q11ContourDensity v *
        Real.log ‖1 - (starRingEnd ℂ) (pinnedRootPlus x) * phase v‖)
      volume 0 (2 * Real.pi) :=
    (continuous_q11ContourDensity.mul (continuous_log_norm h1)).intervalIntegrable _ _
  have hterm2 : IntervalIntegrable
      (fun v : ℝ => q11ContourDensity v *
        Real.log ‖1 - (starRingEnd ℂ) (pinnedRootMinus x) * phase v‖)
      volume 0 (2 * Real.pi) :=
    (continuous_q11ContourDensity.mul (continuous_log_norm h2)).intervalIntegrable _ _
  have hdist (v : ℝ) :
      Real.log ‖(x : ℂ) - Li2Lean.p0EllipsePoint 1 v‖ =
        Real.log contourScale +
          Real.log ‖1 - (starRingEnd ℂ) (pinnedRootPlus x) * phase v‖ +
          Real.log ‖1 - (starRingEnd ℂ) (pinnedRootMinus x) * phase v‖ := by
    have hfact := ellipse_difference_pinned_roots x v
    have hnorm :
        ‖(x : ℂ) - Li2Lean.p0EllipsePoint 1 v‖ =
          contourScale *
            ‖1 - pinnedRootPlus x / phase v‖ *
            ‖1 - pinnedRootMinus x / phase v‖ := by
      rw [show (x : ℂ) - Li2Lean.p0EllipsePoint 1 v =
        -(Li2Lean.p0EllipsePoint 1 v - (x : ℂ)) by ring,
        norm_neg, hfact, norm_mul, norm_mul, norm_mul,
        pinned_alpha_eq_contourScale,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num [contourScale]),
        norm_phase]
      ring
    have hn1 : ‖1 - pinnedRootPlus x / phase v‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      intro hzero
      have h' : phase v = pinnedRootPlus x := by
        have hdiv : pinnedRootPlus x / phase v = 1 :=
          (sub_eq_zero.mp hzero).symm
        have := (div_eq_iff (phase_ne_zero v)).mp hdiv
        simpa using this.symm
      have := congrArg norm h'
      rw [norm_phase] at this
      linarith [hr1]
    have hn2 : ‖1 - pinnedRootMinus x / phase v‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      intro hzero
      have h' : phase v = pinnedRootMinus x := by
        have hdiv : pinnedRootMinus x / phase v = 1 :=
          (sub_eq_zero.mp hzero).symm
        have := (div_eq_iff (phase_ne_zero v)).mp hdiv
        simpa using this.symm
      have := congrArg norm h'
      rw [norm_phase] at this
      linarith [hr2]
    rw [hnorm, Real.log_mul
      (mul_ne_zero (ne_of_gt (by norm_num [contourScale])) hn1) hn2,
      Real.log_mul (ne_of_gt (by norm_num [contourScale])) hn1,
      log_norm_inverse_phase_complex, log_norm_inverse_phase_complex]
  unfold q11ContourPotential q11ContourIntegral
  simp_rw [hdist, mul_add]
  rw [intervalIntegral.integral_add (hconst.add hterm1) hterm2,
    intervalIntegral.integral_add hconst hterm1,
    intervalIntegral.integral_mul_const,
    q11IntegralContourDensity,
    ← q11ContourMass_eq_sum,
    q11_integral_contourDensity_log_norm h1,
    q11_integral_contourDensity_log_norm h2]
  have hp : 2 * Real.pi ≠ 0 := by positivity
  field_simp
  ring

theorem q11ContourPotential_eq_poly (x : ℝ)
    (hxlo : 1 / 4 ≤ x) (hxhi : x ≤ 5 / 4) :
    q11ContourPotential (x : ℂ) =
      q11ContourMass * Real.log contourScale -
        ∑ n ∈ Finset.range 49, q11ContourMoment n *
          (Polynomial.aeval x (pairPolyQ n) / (n : ℝ)) := by
  rw [q11ContourPotential_inside x (by linarith) (by linarith), sub_sub,
    q11ContourLogPolynomial_pair _ _ _ (row1PairPowerSum_root_identity x)]
  simp_rw [aeval_pairPolyQ]

def q11PinnedMassQ : ℚ :=
  (1647154788848 : ℚ) / (3000000000000 : ℚ)

theorem integral_q11Pinned_const (r : ℝ) :
    (∫ _ : ℝ, r ∂q11PinnedReferenceMeasure) = (q11PinnedMassQ : ℝ) * r := by
  rw [integral_const, Measure.real, q11PinnedReferenceMeasure_mass,
    ENNReal.toReal_ofReal (by positivity), pinned_mass_sum]
  unfold q11PinnedMassQ
  norm_num [denominator, smul_eq_mul]

def q11MonomialMomentQ (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range 8,
    q11DensityQ pinnedMassUnits (1 / 8) j *
      ((pinnedEdge (j + 1)) ^ (k + 1) - (pinnedEdge j) ^ (k + 1)) / (k + 1 : ℚ)

theorem integral_q11Pinned_monomial (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂q11PinnedReferenceMeasure) = (q11MonomialMomentQ k : ℝ) := by
  have hcont : Continuous (fun x : ℝ => x ^ k) := continuous_id.pow k
  rw [q11PinnedReferenceMeasure,
    q11IntervalReferenceMeasure_integral_of_continuous hcont
      q11PinnedEdgeReal (fun j => q11PinnedEdgeReal (j + 1)) 8 pinnedMassUnits
      (show 0 < (1 / 8 : ℝ) by norm_num)]
  unfold q11MonomialMomentQ
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj8 : j < 8 := Finset.mem_range.mp hj
  have hle : q11PinnedEdgeReal j ≤ q11PinnedEdgeReal (j + 1) := by
    linarith [q11PinnedEdgeReal_width hj8]
  have hdens : (q11DensityQ pinnedMassUnits (1 / 8) j : ℝ) =
      q11IntervalDensity pinnedMassUnits (1 / 8 : ℝ) j := by
    simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      q11DensityQ_cast pinnedMassUnits (1 / 8) j
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    integral_pow, hdens]
  simp only [q11PinnedEdgeReal]
  ring

theorem integral_q11Pinned_evalL (p : List ℚ) :
    (∫ x : ℝ, PinnedListBasic.evalL x p ∂q11PinnedReferenceMeasure) =
      ∑ k ∈ Finset.range p.length,
        (p.getD k 0 : ℝ) * (q11MonomialMomentQ k : ℝ) := by
  simp_rw [PinnedListBasic.evalL_sum]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_q11Pinned_monomial]
  · intro k _
    exact q11IntervalReferenceMeasure_integrable_of_continuous
      (continuous_const.mul (continuous_id.pow k))
      q11PinnedEdgeReal (fun j => q11PinnedEdgeReal (j + 1)) 8 pinnedMassUnits (1 / 8 : ℝ)

def q11PinnedPowerIntegralQ (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (pTable.getD n []).length,
    (pTable.getD n []).getD k 0 * q11MonomialMomentQ k

theorem integral_q11Pinned_pairPolyQ {n : ℕ} (hn : n < 49) :
    (∫ x : ℝ, Polynomial.aeval x (pairPolyQ n) ∂q11PinnedReferenceMeasure) =
      (q11PinnedPowerIntegralQ n : ℝ) := by
  simp_rw [← evalL_pTable n hn]
  rw [integral_q11Pinned_evalL]
  unfold q11PinnedPowerIntegralQ
  push_cast
  rfl

def q11PinnedContourFinite : ℝ :=
  (q11PinnedMassQ : ℝ) * q11ContourMass * Real.log contourScale -
    ∑ n ∈ Finset.range 49, q11ContourMoment n *
      ((q11PinnedPowerIntegralQ n : ℝ) / (n : ℝ))

theorem q11PinnedContourFinite_eq_sum48 :
    q11PinnedContourFinite =
      ((q11PinnedMassQ * q11ContourMassQ : ℚ) : ℝ) * Real.log contourScale -
        ∑ n ∈ Finset.range 48,
          ((q11PinnedPowerIntegralQ (n + 1) / (n + 1 : ℚ) : ℚ) : ℝ) *
            q11ContourFourierMoment (n + 1) := by
  unfold q11PinnedContourFinite
  have h := Finset.sum_range_succ'
    (fun n => q11ContourMoment n * ((q11PinnedPowerIntegralQ n : ℝ) / (n : ℝ))) 48
  simp only [Nat.cast_zero, div_zero, mul_zero, add_zero] at h
  rw [h, ← q11ContourMassQ_eq]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hm := q11ContourMoment_eq_fourierMoment
    (n := n + 1) (by have := Finset.mem_range.mp hn; omega)
  rw [hm]
  ring

theorem q11Eκν_eq_finite :
    q11Eκν = q11PinnedContourFinite := by
  unfold q11Eκν
  let E : ℝ → ℝ := fun x => q11ContourMass * Real.log contourScale -
    ∑ n ∈ Finset.range 49, q11ContourMoment n *
      (Polynomial.aeval x (pairPolyQ n) / (n : ℝ))
  have hsum : Continuous (fun x : ℝ =>
      ∑ n ∈ Finset.range 49, q11ContourMoment n *
        (Polynomial.aeval x (pairPolyQ n) / (n : ℝ))) := by
    apply continuous_finsetSum
    intro n _
    exact ((pairPolyQ n).continuous_aeval.div_const (n : ℝ)).const_mul _
  have hE : (fun x : ℝ => q11ContourPotential (x : ℂ)) =ᵐ[q11PinnedReferenceMeasure] E := by
    filter_upwards [q11PinnedReferenceMeasure_ae_interval] with x hx
    exact q11ContourPotential_eq_poly x hx.1 hx.2
  rw [integral_congr_ae hE]
  dsimp [E]
  have hconstI : Integrable (fun _ : ℝ => q11ContourMass * Real.log contourScale)
      q11PinnedReferenceMeasure :=
    q11IntervalReferenceMeasure_integrable_of_continuous continuous_const
      q11PinnedEdgeReal (fun j => q11PinnedEdgeReal (j + 1)) 8 pinnedMassUnits (1 / 8 : ℝ)
  have hsumI : Integrable (fun x : ℝ =>
      ∑ n ∈ Finset.range 49, q11ContourMoment n *
        (Polynomial.aeval x (pairPolyQ n) / (n : ℝ))) q11PinnedReferenceMeasure :=
    q11IntervalReferenceMeasure_integrable_of_continuous hsum
      q11PinnedEdgeReal (fun j => q11PinnedEdgeReal (j + 1)) 8 pinnedMassUnits (1 / 8 : ℝ)
  rw [integral_sub hconstI hsumI,
    integral_q11Pinned_const,
    integral_finsetSum]
  · have hterms :
        (∑ n ∈ Finset.range 49,
          ∫ x : ℝ, q11ContourMoment n *
            (Polynomial.aeval x (pairPolyQ n) / (n : ℝ)) ∂q11PinnedReferenceMeasure) =
        ∑ n ∈ Finset.range 49,
          q11ContourMoment n * ((q11PinnedPowerIntegralQ n : ℝ) / (n : ℝ)) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [integral_const_mul, integral_div,
        integral_q11Pinned_pairPolyQ (Finset.mem_range.mp hn)]
    rw [hterms]
    unfold q11PinnedContourFinite
    ring
  · intro n _
    exact q11IntervalReferenceMeasure_integrable_of_continuous
      (((pairPolyQ n).continuous_aeval.div_const (n : ℝ)).const_mul _)
      q11PinnedEdgeReal (fun j => q11PinnedEdgeReal (j + 1)) 8 pinnedMassUnits (1 / 8 : ℝ)

def q11PinnedContourI : CA.Contour.QI :=
  CA.Contour.QI.sub
    (CA.Contour.QI.smul (q11PinnedMassQ * q11ContourMassQ) logScaleI)
    (CA.Contour.QI.sumIdx 48 (fun n =>
      CA.Contour.QI.rnd
        (CA.Contour.QI.smul
          (q11PinnedPowerIntegralQ (n + 1) / (n + 1 : ℚ))
          (q11MomI (n + 1)))))

theorem q11PinnedContourI_mem : q11PinnedContourI.mem q11Eκν := by
  rw [q11Eκν_eq_finite, q11PinnedContourFinite_eq_sum48]
  unfold q11PinnedContourI
  refine CA.Contour.QI.mem_sub
    (CA.Contour.QI.mem_smul (q11PinnedMassQ * q11ContourMassQ) logScaleI_mem)
    (CA.Contour.QI.mem_sumIdx fun n hn => ?_)
  exact CA.Contour.QI.mem_rnd
    (CA.Contour.QI.mem_smul
      (q11PinnedPowerIntegralQ (n + 1) / (n + 1 : ℚ))
      (q11MomI_mem (k := n + 1) (by omega)))


end
end Li2Lean.P0.Q11Data

end
