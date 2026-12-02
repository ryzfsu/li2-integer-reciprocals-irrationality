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

theorem rowsSplit_116_chainOK : chainOK rows116 (591 / 80 : ℚ) (2383 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_116_chain : ExactChain rows116 (591 / 80 : ℚ) (2383 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_116_chainOK)

theorem rowsSplit_116_floor :
    rows116.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_116_widths : ∀ c ∈ rows116, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_116_chain

theorem rowsSplit_116_nonempty : rows116 ≠ [] :=
  exactChain_ne_nil rowsSplit_116_chain

theorem rowsSplit_116_first : rows116.head?.map ReceiptCell.lo = some (591 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_116_last : rows116.getLast?.map ReceiptCell.hi = some (2383 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_116_length : rows116.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
