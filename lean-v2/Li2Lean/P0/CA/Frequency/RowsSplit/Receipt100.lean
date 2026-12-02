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

theorem rowsSplit_100_chainOK : chainOK rows100 (103 / 16 : ℚ) (2079 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_100_chain : ExactChain rows100 (103 / 16 : ℚ) (2079 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_100_chainOK)

theorem rowsSplit_100_floor :
    rows100.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_100_widths : ∀ c ∈ rows100, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_100_chain

theorem rowsSplit_100_nonempty : rows100 ≠ [] :=
  exactChain_ne_nil rowsSplit_100_chain

theorem rowsSplit_100_first : rows100.head?.map ReceiptCell.lo = some (103 / 16 : ℚ) := by
  decide +kernel

theorem rowsSplit_100_last : rows100.getLast?.map ReceiptCell.hi = some (2079 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_100_length : rows100.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
