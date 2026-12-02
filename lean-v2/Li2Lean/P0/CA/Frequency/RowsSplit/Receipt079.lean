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

theorem rowsSplit_079_chainOK : chainOK rows079 (1661 / 320 : ℚ) (21 / 4 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_079_chain : ExactChain rows079 (1661 / 320 : ℚ) (21 / 4 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_079_chainOK)

theorem rowsSplit_079_floor :
    rows079.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_079_widths : ∀ c ∈ rows079, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_079_chain

theorem rowsSplit_079_nonempty : rows079 ≠ [] :=
  exactChain_ne_nil rowsSplit_079_chain

theorem rowsSplit_079_first : rows079.head?.map ReceiptCell.lo = some (1661 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_079_last : rows079.getLast?.map ReceiptCell.hi = some (21 / 4 : ℚ) := by
  decide +kernel

theorem rowsSplit_079_length : rows079.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
