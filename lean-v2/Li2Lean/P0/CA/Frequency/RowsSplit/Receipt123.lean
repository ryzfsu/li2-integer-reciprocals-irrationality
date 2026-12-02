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

theorem rowsSplit_123_chainOK : chainOK rows123 (2497 / 320 : ℚ) (629 / 80 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_123_chain : ExactChain rows123 (2497 / 320 : ℚ) (629 / 80 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_123_chainOK)

theorem rowsSplit_123_floor :
    rows123.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_123_widths : ∀ c ∈ rows123, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_123_chain

theorem rowsSplit_123_nonempty : rows123 ≠ [] :=
  exactChain_ne_nil rowsSplit_123_chain

theorem rowsSplit_123_first : rows123.head?.map ReceiptCell.lo = some (2497 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_123_last : rows123.getLast?.map ReceiptCell.hi = some (629 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_123_length : rows123.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
