/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group06
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_097_chainOK : chainOK rows097 (2003 / 320 : ℚ) (1011 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_097_chain : ExactChain rows097 (2003 / 320 : ℚ) (1011 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_097_chainOK)

theorem rowsSplit_097_floor :
    rows097.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_097_widths : ∀ c ∈ rows097, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_097_chain

theorem rowsSplit_097_nonempty : rows097 ≠ [] :=
  exactChain_ne_nil rowsSplit_097_chain

theorem rowsSplit_097_first : rows097.head?.map ReceiptCell.lo = some (2003 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_097_last : rows097.getLast?.map ReceiptCell.hi = some (1011 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_097_length : rows097.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
