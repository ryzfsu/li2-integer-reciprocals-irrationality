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

public import Li2Lean.AllN.Q11QLogRemainingBoundsSplit.SelfEnergy
public import Li2Lean.AllN.Q11QLogRemainingBoundsSplit.FrequencyBounds
public import Li2Lean.AllN.Q11QLogRemainingBoundsSplit.PinnedBounds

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

local instance : IsFiniteMeasure q11PinnedReferenceMeasure :=
  ⟨by rw [q11PinnedReferenceMeasure_mass]; exact ENNReal.ofReal_lt_top⟩

local instance : IsFiniteMeasure q11FrequencyReferenceMeasure :=
  ⟨by rw [q11FrequencyReferenceMeasure_univ]; exact ENNReal.one_lt_top⟩

local instance : IsFiniteMeasure q11ContourParamMeasure :=
  ⟨by rw [q11ContourParamMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-! ## 5. Full `Q11QLogEnvelopeInputs` assembly and `q11QLogLower` -/

def q11TotalLower : IntRatio :=
  ⟨-635535679, 1000000000⟩

theorem q11TotalLower_den_pos : 0 < q11TotalLower.den := by
  decide +kernel

theorem q11TotalLower_le_terms :
    ratioToReal q11TotalLower ≤
      ratioToReal q11LowerPinnedPinned + ratioToReal q11LowerPinnedContour +
        ratioToReal q11LowerContourPinned + ratioToReal lowerContourContour +
        ratioToReal q11LowerFrequencyFrequency + ratioToReal q11LowerPinnedFrequency +
        ratioToReal q11LowerContourFrequency := by
  have hcc := lowerContourContour_ge_decimal
  have hsum : ratioToReal q11TotalLower ≤
      ratioToReal q11LowerPinnedPinned + ratioToReal q11LowerPinnedContour +
        ratioToReal q11LowerContourPinned + (-193059871 / 1000000000 : ℝ) +
        ratioToReal q11LowerFrequencyFrequency + ratioToReal q11LowerPinnedFrequency +
        ratioToReal q11LowerContourFrequency := by
    norm_num [ratioToReal, q11TotalLower, q11LowerPinnedPinned,
      q11LowerPinnedContour, q11LowerContourPinned,
      q11LowerFrequencyFrequency, q11LowerPinnedFrequency, q11LowerContourFrequency]
  linarith

theorem q11TotalLower_margin_check :
    ratioLtBool qLogLower q11TotalLower = true := by
  decide +kernel

/-- Complete, sorry-free `Q11QLogEnvelopeInputs` witness for `q = 11`. -/
def q11_qlog_envelope_inputs_actual : Q11QLogEnvelopeInputs where
  pinnedSelfIntegrable := q11PinnedComplexPotential_pinned_integrable
  pinnedFrequencyIntegrable :=
    Li2Lean.P0.Q11Data.q11ReflectedFrequencyPotential_pinned_integrable
  contourFrequencyIntegrable := q11ReflectedFrequencyPotential_contour_integrable
  lowerPinnedPinned := q11LowerPinnedPinned
  lowerPinnedContour := q11LowerPinnedContour
  lowerContourPinned := q11LowerContourPinned
  lowerContourContour := lowerContourContour
  lowerPinnedFrequency := q11LowerPinnedFrequency
  lowerContourFrequency := q11LowerContourFrequency
  lowerFrequencyFrequency := q11LowerFrequencyFrequency
  totalLower := q11TotalLower
  pinnedPinned_den_pos := q11LowerPinnedPinned_den_pos
  pinnedContour_den_pos := q11LowerPinnedContour_den_pos
  contourPinned_den_pos := q11LowerContourPinned_den_pos
  contourContour_den_pos := lowerContourContour_den_pos
  pinnedFrequency_den_pos := q11LowerPinnedFrequency_den_pos
  contourFrequency_den_pos := q11LowerContourFrequency_den_pos
  frequencyFrequency_den_pos := q11LowerFrequencyFrequency_den_pos
  total_den_pos := q11TotalLower_den_pos
  pinnedPinned_le := q11LowerPinnedPinned_le
  pinnedContour_le := q11LowerPinnedContour_le
  contourPinned_le := q11LowerContourPinned_le
  contourContour_le := q11Eνν_lower
  pinnedFrequency_le := q11LowerPinnedFrequency_le
  contourFrequency_le := q11LowerContourFrequency_le
  frequencyFrequency_le := q11LowerFrequencyFrequency_le
  total_le_terms := q11TotalLower_le_terms
  margin_check := q11TotalLower_margin_check

/-- Unconditional proof of `q11QLogLower` (`-635537 / 1000000 < q11ActualReference.qLog`). -/
theorem q11ActualReference_qLog_lower_proved : q11QLogLower :=
  q11ActualReference_qLog_lower_of_envelope q11_qlog_envelope_inputs_actual

end
end Li2Lean.P0.Q11Data

#print axioms Li2Lean.P0.Q11Data.q11LowerContourFrequency_le
#print axioms Li2Lean.P0.Q11Data.q11LowerPinnedContour_le
#print axioms Li2Lean.P0.Q11Data.q11LowerContourPinned_le
#print axioms Li2Lean.P0.Q11Data.q11ActualReference_qLog_lower_proved

end
