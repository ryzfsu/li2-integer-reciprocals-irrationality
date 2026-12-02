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

local instance qlogSplitSelfEnergyFinite1 : IsFiniteMeasure q11PinnedReferenceMeasure :=
  ⟨by rw [q11PinnedReferenceMeasure_mass]; exact ENNReal.ofReal_lt_top⟩

local instance qlogSplitSelfEnergyFinite2 : IsFiniteMeasure q11FrequencyReferenceMeasure :=
  ⟨by rw [q11FrequencyReferenceMeasure_univ]; exact ENNReal.one_lt_top⟩

local instance qlogSplitSelfEnergyFinite3 : IsFiniteMeasure q11ContourParamMeasure :=
  ⟨by rw [q11ContourParamMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-! ## 2. `lowerContourContour` from master `Q11ContourSelfEnergyEnclosure` -/

private theorem q11SelfEnergyI_lo_check :
    decide ((-193059871 / 1000000000 : ℚ) ≤ q11SelfEnergyI.lo) = true := by
  decide +kernel

theorem lowerContourContour_ge_decimal :
    (-193059871 / 1000000000 : ℝ) ≤ ratioToReal lowerContourContour := by
  have hle_q : (-193059871 / 1000000000 : ℚ) ≤ q11SelfEnergyI.lo :=
    of_decide_eq_true q11SelfEnergyI_lo_check
  have hle_r : ((-193059871 / 1000000000 : ℚ) : ℝ) ≤ (q11SelfEnergyI.lo : ℝ) := by
    exact_mod_cast hle_q
  have hratio : ratioToReal lowerContourContour = (q11SelfEnergyI.lo : ℝ) := by
    change (q11SelfEnergyI.lo.num : ℝ) / (q11SelfEnergyI.lo.den : ℝ) = (q11SelfEnergyI.lo : ℝ)
    exact_mod_cast (Rat.num_div_den q11SelfEnergyI.lo)
  rw [hratio]
  refine le_trans ?_ hle_r
  norm_num


end
end Li2Lean.P0.Q11Data

end
