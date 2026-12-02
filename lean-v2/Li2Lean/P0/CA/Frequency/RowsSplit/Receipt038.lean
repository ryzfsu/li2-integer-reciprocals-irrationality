/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group02
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_038_chainOK : chainOK rows038 (441 / 160 : ℚ) (901 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_038_chain : ExactChain rows038 (441 / 160 : ℚ) (901 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_038_chainOK)

theorem rowsSplit_038_floor :
    rows038.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_038_widths : ∀ c ∈ rows038, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_038_chain

theorem rowsSplit_038_nonempty : rows038 ≠ [] :=
  exactChain_ne_nil rowsSplit_038_chain

theorem rowsSplit_038_first : rows038.head?.map ReceiptCell.lo = some (441 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_038_last : rows038.getLast?.map ReceiptCell.hi = some (901 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_038_length : rows038.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
