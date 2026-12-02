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

local instance qlogSplitFrequencyAnalyticFinite1 : IsFiniteMeasure q11PinnedReferenceMeasure :=
  ⟨by rw [q11PinnedReferenceMeasure_mass]; exact ENNReal.ofReal_lt_top⟩

local instance qlogSplitFrequencyAnalyticFinite2 : IsFiniteMeasure q11FrequencyReferenceMeasure :=
  ⟨by rw [q11FrequencyReferenceMeasure_univ]; exact ENNReal.one_lt_top⟩

local instance qlogSplitFrequencyAnalyticFinite3 : IsFiniteMeasure q11ContourParamMeasure :=
  ⟨by rw [q11ContourParamMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-! ## 3. `lowerContourFrequency` (`q11Eνμ`) via the exterior Fourier primitive -/

theorem q11Eνμ_eq_frequency_integral :
    q11Eνμ = ∫ t, q11ContourPotential (-(t : ℂ)) ∂q11FrequencyReferenceMeasure := by
  unfold q11Eνμ q11ReflectedFrequencyPotential
  rw [integral_integral_swap q11_contour_frequency_log_integrable]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [q11ContourPotential_eq_integral]
  apply integral_congr_ae
  filter_upwards [] with z
  have hnorm : ‖z + (t : ℂ)‖ = ‖-(t : ℂ) - z‖ := by
    calc
      ‖z + (t : ℂ)‖ = ‖-(z + (t : ℂ))‖ := by rw [norm_neg]
      _ = ‖-(t : ℂ) - z‖ := by congr 1 <;> ring
  rw [hnorm]

def q11OutsideCoefficient (n : ℕ) : ℝ :=
  (1 + contourRatio ^ n) * q11ContourMoment n / (n : ℝ)

theorem q11OutsideCoefficient_zero : q11OutsideCoefficient 0 = 0 := by
  simp [q11OutsideCoefficient]

def q11OutsideContourPrimitive (t : ℝ) : ℝ :=
  q11ContourMass * outsideLogPrimitive (outsideRadius t) -
    ∑ n ∈ Finset.range 49, q11OutsideCoefficient n *
      outsidePowerPrimitive n (outsideRadius t)

theorem q11OutsideContourPrimitive_eq_sum48 (t : ℝ) :
    q11OutsideContourPrimitive t =
      q11ContourMass * outsideLogPrimitive (outsideRadius t) -
        ∑ n ∈ Finset.range 48, q11OutsideCoefficient (n + 1) *
          outsidePowerPrimitive (n + 1) (outsideRadius t) := by
  unfold q11OutsideContourPrimitive
  have h := Finset.sum_range_succ'
    (fun n => q11OutsideCoefficient n * outsidePowerPrimitive n (outsideRadius t)) 48
  rw [q11OutsideCoefficient_zero, zero_mul, add_zero] at h
  rw [h]

theorem hasDerivAt_q11OutsideContourPrimitive {t : ℝ} (ht : 1 / 2 ≤ t) :
    HasDerivAt q11OutsideContourPrimitive (q11ContourPotential (-(t : ℂ))) t := by
  have hR := hasDerivAt_outsideRadius ht
  have hR0 : outsideRadius t ≠ 0 := (outsideRadius_pos ht).ne'
  have hJ := outsideRadius_jacobian ht
  have hlog : HasDerivAt (fun s => outsideLogPrimitive (outsideRadius s))
      (Real.log (outsideRadius t)) t := by
    have h := (hasDerivAt_outsideLogPrimitive hR0).comp t hR
    refine h.congr_deriv ?_
    rw [mul_assoc, hJ, mul_one]
  have hpow : ∀ n, HasDerivAt (fun s => outsidePowerPrimitive n (outsideRadius s))
      (outsideParameter t ^ n) t := by
    intro n
    have h := (hasDerivAt_outsidePowerPrimitive n hR0).comp t hR
    refine h.congr_deriv ?_
    rw [mul_assoc, hJ, mul_one]
    simp [outsideParameter]
  have hsum := HasDerivAt.fun_sum (u := Finset.range 49)
    (fun n _ => (hpow n).const_mul (q11OutsideCoefficient n))
  have h := (hlog.const_mul q11ContourMass).sub hsum
  refine h.congr_deriv ?_
  rw [q11ContourPotential_neg t ht]
  rfl

theorem continuousAt_q11OutsideFormula {t : ℝ} (ht : 1 / 2 ≤ t) :
    ContinuousAt (fun s =>
      q11ContourMass * Real.log (outsideRadius s) -
        ∑ n ∈ Finset.range 49, q11OutsideCoefficient n * outsideParameter s ^ n) t := by
  have hR := (hasDerivAt_outsideRadius ht).continuousAt
  have hR0 : outsideRadius t ≠ 0 := (outsideRadius_pos ht).ne'
  have hparam : DifferentiableAt ℝ outsideParameter t :=
    ((hasDerivAt_const t (-contourScale)).div (hasDerivAt_outsideRadius ht) hR0).differentiableAt
  have hsum : ContinuousAt (fun s =>
      ∑ n ∈ Finset.range 49, q11OutsideCoefficient n * outsideParameter s ^ n) t :=
    (HasDerivAt.fun_sum (fun n _ => (hparam.hasDerivAt.pow n).const_mul
      (q11OutsideCoefficient n))).continuousAt
  exact (continuousAt_const.mul (hR.log hR0)).sub hsum

theorem continuousOn_q11ContourPotential_neg :
    ContinuousOn (fun t : ℝ => q11ContourPotential (-(t : ℂ))) (Set.Ici (1 / 2)) := by
  have hform : ContinuousOn (fun s =>
      q11ContourMass * Real.log (outsideRadius s) -
        ∑ n ∈ Finset.range 49, q11OutsideCoefficient n * outsideParameter s ^ n)
      (Set.Ici (1 / 2)) := fun t ht =>
    (continuousAt_q11OutsideFormula ht).continuousWithinAt
  apply hform.congr
  intro t ht
  exact q11ContourPotential_neg t ht

theorem integrableOn_q11ContourPotential_neg_Icc {a b : ℝ} (ha : 1 / 2 ≤ a) :
    IntegrableOn (fun t : ℝ => q11ContourPotential (-(t : ℂ))) (Set.Icc a b) volume := by
  have hcont := continuousOn_q11ContourPotential_neg.mono
    (show Set.Icc a b ⊆ Set.Ici (1 / 2) from fun _ ht => ha.trans ht.1)
  exact hcont.integrableOn_Icc

theorem integrableOn_q11ContourPotential_neg_Ico {a b : ℝ} (ha : 1 / 2 ≤ a) :
    IntegrableOn (fun t : ℝ => q11ContourPotential (-(t : ℂ))) (Set.Ico a b) volume :=
  (integrableOn_q11ContourPotential_neg_Icc ha).mono_set Set.Ico_subset_Icc_self

theorem integral_q11ContourPotential_neg {a b : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, q11ContourPotential (-(t : ℂ))) =
      q11OutsideContourPrimitive b - q11OutsideContourPrimitive a := by
  have ht : ∀ t ∈ Set.uIcc a b, 1 / 2 ≤ t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact ha.trans ht.1
  have hcont : ContinuousOn (fun t : ℝ => q11ContourPotential (-(t : ℂ)))
      (Set.uIcc a b) := by
    have hform : ContinuousOn (fun s =>
        q11ContourMass * Real.log (outsideRadius s) -
          ∑ n ∈ Finset.range 49, q11OutsideCoefficient n * outsideParameter s ^ n)
        (Set.uIcc a b) := fun t ht' =>
      (continuousAt_q11OutsideFormula (ht t ht')).continuousWithinAt
    apply hform.congr
    intro t ht'
    exact q11ContourPotential_neg t (ht t ht')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht' => hasDerivAt_q11OutsideContourPrimitive (ht t ht')) hcont.intervalIntegrable

theorem q11FrequencyEdge_ge_half {j : ℕ} (hj : j ≤ 4) :
    (1 / 2 : ℚ) ≤ frequencyEdge j := by
  interval_cases j <;> norm_num [frequencyEdge, frequencyEdge2Units]

theorem q11FrequencyEdgeReal_ge_half {j : ℕ} (hj : j ≤ 4) :
    (1 / 2 : ℝ) ≤ q11FrequencyEdgeReal j := by
  unfold q11FrequencyEdgeReal
  exact CA.Frequency.half_le_cast (q11FrequencyEdge_ge_half hj)

theorem q11FrequencyEdgeReal_le_succ {j : ℕ} (hj : j < 4) :
    q11FrequencyEdgeReal j ≤ q11FrequencyEdgeReal (j + 1) := by
  linarith [q11FrequencyEdgeReal_width hj]

theorem integral_q11ContourPotential_neg_frequency :
    (∫ t, q11ContourPotential (-(t : ℂ)) ∂q11FrequencyReferenceMeasure) =
      ∑ j ∈ Finset.range 4, q11IntervalDensity frequencyMassUnits 1 j *
        (q11OutsideContourPrimitive (q11FrequencyEdgeReal (j + 1)) -
          q11OutsideContourPrimitive (q11FrequencyEdgeReal j)) := by
  unfold q11FrequencyReferenceMeasure q11IntervalReferenceMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj4 : j < 4 := Finset.mem_range.mp hj
    have ha : (1 / 2 : ℝ) ≤ q11FrequencyEdgeReal j :=
      q11FrequencyEdgeReal_ge_half (by omega)
    have hab : q11FrequencyEdgeReal j ≤ q11FrequencyEdgeReal (j + 1) :=
      q11FrequencyEdgeReal_le_succ hj4
    rw [integral_smul_measure,
      ENNReal.toReal_ofReal (q11IntervalDensity_nonneg frequencyMassUnits (by norm_num) j),
      integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab,
      integral_q11ContourPotential_neg ha hab]
    rfl
  · intro j hj
    have hj4 : j < 4 := Finset.mem_range.mp hj
    exact (integrableOn_q11ContourPotential_neg_Ico
      (q11FrequencyEdgeReal_ge_half (by omega))).smul_measure ENNReal.ofReal_ne_top

theorem q11OutsideCoefficient_eq_fourier {n : ℕ} (hn : n < 48) :
    q11OutsideCoefficient (n + 1) =
      (1 + contourRatio ^ (n + 1)) * q11ContourFourierMoment (n + 1) / (n + 1 : ℝ) := by
  unfold q11OutsideCoefficient
  rw [q11ContourMoment_eq_fourierMoment (by omega)]
  simp [Nat.cast_add, Nat.cast_one]

def q11OutsidePrimitiveI (t : ℚ) : CA.Contour.QI :=
  CA.Contour.QI.rnd
    (CA.Contour.QI.sub
      (CA.Contour.QI.smul q11ContourMassQ
        (ActualReferenceQLogOutsideCheck.logPrimitiveI t))
      (CA.Contour.QI.sumIdx 48 (fun n =>
        CA.Contour.QI.rnd
          (CA.Contour.QI.mul (q11BComp n)
            (ActualReferenceQLogOutsideCheck.powerPrimitiveI n t)))))

theorem q11OutsidePrimitiveI_mem {t : ℚ} (ht : 1 / 2 ≤ t) :
    (q11OutsidePrimitiveI t).mem (q11OutsideContourPrimitive (t : ℝ)) := by
  have htR : (1 / 2 : ℝ) ≤ (t : ℝ) := CA.Frequency.half_le_cast ht
  rw [q11OutsideContourPrimitive_eq_sum48, ← q11ContourMassQ_eq,
    outsideLogPrimitive_eq_checker htR]
  have hsum :
      (∑ n ∈ Finset.range 48,
        q11OutsideCoefficient (n + 1) *
          outsidePowerPrimitive (n + 1) (outsideRadius (t : ℝ))) =
      ∑ n ∈ Finset.range 48,
        ((1 + contourRatio ^ (n + 1)) * q11ContourFourierMoment (n + 1) / (n + 1 : ℝ)) *
          ActualReferenceQLogOutsideCheck.powerPrimitive n (t : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [q11OutsideCoefficient_eq_fourier (Finset.mem_range.mp hn),
      outsidePowerPrimitive_eq_checker]
  rw [hsum]
  exact CA.Contour.QI.mem_rnd
    (CA.Contour.QI.mem_sub
      (CA.Contour.QI.mem_smul q11ContourMassQ
        (ActualReferenceQLogOutsideCheck.logPrimitiveI_mem ht))
      (CA.Contour.QI.mem_sumIdx fun n hn =>
        CA.Contour.QI.mem_rnd
          (CA.Contour.QI.mem_mul (q11BComp_mem hn)
            (ActualReferenceQLogOutsideCheck.powerPrimitiveI_mem ht n))))

def q11FrequencyContourI : CA.Contour.QI :=
  CA.Contour.QI.sumIdx 4 (fun j =>
    CA.Contour.QI.rnd
      (CA.Contour.QI.smul (q11DensityQ frequencyMassUnits 1 j)
        (CA.Contour.QI.sub
          (q11OutsidePrimitiveI (frequencyEdge (j + 1)))
          (q11OutsidePrimitiveI (frequencyEdge j)))))

theorem q11FrequencyContourI_mem : q11FrequencyContourI.mem q11Eνμ := by
  rw [q11Eνμ_eq_frequency_integral, integral_q11ContourPotential_neg_frequency]
  unfold q11FrequencyContourI
  apply CA.Contour.QI.mem_sumIdx
  intro j hj
  have hj4 : j < 4 := hj
  have h0 : (1 / 2 : ℚ) ≤ frequencyEdge j := q11FrequencyEdge_ge_half (by omega)
  have h1 : (1 / 2 : ℚ) ≤ frequencyEdge (j + 1) := q11FrequencyEdge_ge_half (by omega)
  have hsub := CA.Contour.QI.mem_sub
    (q11OutsidePrimitiveI_mem h1) (q11OutsidePrimitiveI_mem h0)
  have hsmul := CA.Contour.QI.mem_rnd
    (CA.Contour.QI.mem_smul (q11DensityQ frequencyMassUnits 1 j) hsub)
  simpa only [q11DensityQ_cast, Rat.cast_one, q11FrequencyEdgeReal] using hsmul


end
end Li2Lean.P0.Q11Data

end
