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

theorem rowsSplit_109_chainOK : chainOK rows109 (2231 / 320 : ℚ) (225 / 32 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_109_chain : ExactChain rows109 (2231 / 320 : ℚ) (225 / 32 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_109_chainOK)

theorem rowsSplit_109_floor :
    rows109.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_109_widths : ∀ c ∈ rows109, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_109_chain

theorem rowsSplit_109_nonempty : rows109 ≠ [] :=
  exactChain_ne_nil rowsSplit_109_chain

theorem rowsSplit_109_first : rows109.head?.map ReceiptCell.lo = some (2231 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_109_last : rows109.getLast?.map ReceiptCell.hi = some (225 / 32 : ℚ) := by
  decide +kernel

theorem rowsSplit_109_length : rows109.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
