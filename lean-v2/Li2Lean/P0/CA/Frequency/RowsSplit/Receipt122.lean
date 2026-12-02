/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group07
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_122_chainOK : chainOK rows122 (1239 / 160 : ℚ) (2497 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_122_chain : ExactChain rows122 (1239 / 160 : ℚ) (2497 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_122_chainOK)

theorem rowsSplit_122_floor :
    rows122.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_122_widths : ∀ c ∈ rows122, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_122_chain

theorem rowsSplit_122_nonempty : rows122 ≠ [] :=
  exactChain_ne_nil rowsSplit_122_chain

theorem rowsSplit_122_first : rows122.head?.map ReceiptCell.lo = some (1239 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_122_last : rows122.getLast?.map ReceiptCell.hi = some (2497 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_122_length : rows122.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
