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

theorem rowsSplit_120_chainOK : chainOK rows120 (61 / 8 : ℚ) (2459 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_120_chain : ExactChain rows120 (61 / 8 : ℚ) (2459 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_120_chainOK)

theorem rowsSplit_120_floor :
    rows120.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_120_widths : ∀ c ∈ rows120, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_120_chain

theorem rowsSplit_120_nonempty : rows120 ≠ [] :=
  exactChain_ne_nil rowsSplit_120_chain

theorem rowsSplit_120_first : rows120.head?.map ReceiptCell.lo = some (61 / 8 : ℚ) := by
  decide +kernel

theorem rowsSplit_120_last : rows120.getLast?.map ReceiptCell.hi = some (2459 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_120_length : rows120.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
