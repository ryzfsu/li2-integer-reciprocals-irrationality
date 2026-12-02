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

local instance qlogSplitFourierFinite1 : IsFiniteMeasure q11PinnedReferenceMeasure :=
  ⟨by rw [q11PinnedReferenceMeasure_mass]; exact ENNReal.ofReal_lt_top⟩

local instance qlogSplitFourierFinite2 : IsFiniteMeasure q11FrequencyReferenceMeasure :=
  ⟨by rw [q11FrequencyReferenceMeasure_univ]; exact ENNReal.one_lt_top⟩

local instance qlogSplitFourierFinite3 : IsFiniteMeasure q11ContourParamMeasure :=
  ⟨by rw [q11ContourParamMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-! ## 1. Exterior Fourier bridges using `q11ContourLogPolynomial` from `Q11ContourFourier` -/

theorem q11_integral_contourDensity_log_norm {a : ℂ} (ha : ‖a‖ < 1) :
    (∫ u in (0 : ℝ)..(2 * Real.pi),
      q11ContourDensity u * Real.log ‖1 - a * phase u‖) =
      -(2 * Real.pi) * q11ContourLogPolynomial a :=
  q11ContourLogNorm_fejer a ha

theorem q11ContourPotential_neg_polynomial (t : ℝ) (ht : (1 / 2 : ℝ) ≤ t) :
    q11ContourPotential (-(t : ℂ)) =
      q11ContourMass * Real.log (outsideRadius t) -
        q11ContourLogPolynomial (outsideParameter t : ℂ) -
        q11ContourLogPolynomial ((contourRatio * outsideParameter t : ℝ) : ℂ) := by
  have h0 : IntervalIntegrable
      (fun u => q11ContourDensity u * Real.log (outsideRadius t)) volume 0 (2 * Real.pi) :=
    (continuous_q11ContourDensity.mul continuous_const).intervalIntegrable _ _
  have h1 : IntervalIntegrable
      (fun u => q11ContourDensity u *
        Real.log ‖1 - (outsideParameter t : ℂ) * phase u‖) volume 0 (2 * Real.pi) :=
    (continuous_q11ContourDensity.mul
      (continuous_log_norm (outsideParameter_norm_lt_one ht))).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun u => q11ContourDensity u *
        Real.log ‖1 - ((contourRatio * outsideParameter t : ℝ) : ℂ) * phase u‖)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    apply continuous_q11ContourDensity.mul
    apply continuous_log_norm
    simpa only [Complex.ofReal_mul] using outsideCorrection_norm_lt_one ht
  unfold q11ContourPotential q11ContourIntegral
  simp_rw [outside_log_distance ht, mul_add]
  rw [intervalIntegral.integral_add (h0.add h1) h2,
    intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_mul_const,
    q11IntegralContourDensity, q11ContourWeight_sum,
    q11_integral_contourDensity_log_norm (outsideParameter_norm_lt_one ht),
    q11_integral_contourDensity_log_norm (by
      simpa only [Complex.ofReal_mul] using outsideCorrection_norm_lt_one ht)]
  unfold q11ContourMass
  field_simp
  ring

def q11ContourMoment (n : ℕ) : ℝ :=
  (1 - (n : ℝ) / 49) *
    ∑ j : Fin contourNodeCount,
      q11ContourWeight j * Real.cos ((n : ℝ) * contourAngle j)

theorem q11ContourLogPolynomial_ofReal (x : ℝ) :
    q11ContourLogPolynomial (x : ℂ) =
      ∑ n ∈ Finset.range 49, q11ContourMoment n * (x ^ n / (n : ℝ)) := by
  unfold q11ContourLogPolynomial
  simp_rw [fejerLogPolynomial_ofReal_re, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  unfold q11ContourMoment
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem q11ContourPotential_neg (t : ℝ) (ht : (1 / 2 : ℝ) ≤ t) :
    q11ContourPotential (-(t : ℂ)) =
      q11ContourMass * Real.log (outsideRadius t) -
        ∑ n ∈ Finset.range 49,
          ((1 + contourRatio ^ n) * q11ContourMoment n / (n : ℝ)) *
            outsideParameter t ^ n := by
  rw [q11ContourPotential_neg_polynomial t ht,
    q11ContourLogPolynomial_ofReal, q11ContourLogPolynomial_ofReal,
    sub_sub, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_pow]
  ring

theorem q11ContourMoment_zero : q11ContourMoment 0 = q11ContourMass := by
  unfold q11ContourMoment q11ContourMass
  simp [q11ContourWeight_sum]

theorem q11ContourMoment_eq_fourierMoment {n : ℕ} (hn : n ≤ 48) :
    q11ContourMoment n = q11ContourFourierMoment n := by
  unfold q11ContourMoment q11ContourFourierMoment
  split_ifs
  rfl


end
end Li2Lean.P0.Q11Data

end
