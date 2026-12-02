/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group04
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_068_chainOK : chainOK rows068 (363 / 80 : ℚ) (1471 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_068_chain : ExactChain rows068 (363 / 80 : ℚ) (1471 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_068_chainOK)

theorem rowsSplit_068_floor :
    rows068.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_068_widths : ∀ c ∈ rows068, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_068_chain

theorem rowsSplit_068_nonempty : rows068 ≠ [] :=
  exactChain_ne_nil rowsSplit_068_chain

theorem rowsSplit_068_first : rows068.head?.map ReceiptCell.lo = some (363 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_068_last : rows068.getLast?.map ReceiptCell.hi = some (1471 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_068_length : rows068.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
