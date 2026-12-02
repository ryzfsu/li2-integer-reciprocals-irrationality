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
public import Li2Lean.AllN.Q11QLogRemainingBoundsSplit.PinnedAnalytic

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

local instance qlogSplitPinnedBoundsFinite1 : IsFiniteMeasure q11PinnedReferenceMeasure :=
  ⟨by rw [q11PinnedReferenceMeasure_mass]; exact ENNReal.ofReal_lt_top⟩

local instance qlogSplitPinnedBoundsFinite2 : IsFiniteMeasure q11FrequencyReferenceMeasure :=
  ⟨by rw [q11FrequencyReferenceMeasure_univ]; exact ENNReal.one_lt_top⟩

local instance qlogSplitPinnedBoundsFinite3 : IsFiniteMeasure q11ContourParamMeasure :=
  ⟨by rw [q11ContourParamMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

def q11LowerPinnedContour : IntRatio :=
  ⟨85664740, 1000000000⟩

def q11LowerContourPinned : IntRatio :=
  ⟨85664740, 1000000000⟩

theorem q11LowerPinnedContour_den_pos : 0 < q11LowerPinnedContour.den := by
  decide +kernel

theorem q11LowerContourPinned_den_pos : 0 < q11LowerContourPinned.den := by
  decide +kernel

private theorem q11PinnedContourI_lo_check :
    decide ((85664740 / 1000000000 : ℚ) ≤ q11PinnedContourI.lo) = true := by
  decide +kernel

theorem q11LowerPinnedContour_le :
    ratioToReal q11LowerPinnedContour ≤ q11Eκν := by
  have hle_q : (85664740 / 1000000000 : ℚ) ≤ q11PinnedContourI.lo :=
    of_decide_eq_true q11PinnedContourI_lo_check
  have hle_r : ((85664740 / 1000000000 : ℚ) : ℝ) ≤ (q11PinnedContourI.lo : ℝ) := by
    exact_mod_cast hle_q
  have hmem := q11PinnedContourI_mem.1
  refine le_trans ?_ (le_trans hle_r hmem)
  norm_num [q11LowerPinnedContour, ratioToReal]

theorem q11LowerContourPinned_le :
    ratioToReal q11LowerContourPinned ≤ q11Eνκ := by
  rw [q11Eνκ_eq_Eκν]
  exact q11LowerPinnedContour_le


end
end Li2Lean.P0.Q11Data

end
