/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group00
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_007_chainOK : chainOK rows007 (293 / 320 : ℚ) (39 / 40 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_007_chain : ExactChain rows007 (293 / 320 : ℚ) (39 / 40 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_007_chainOK)

theorem rowsSplit_007_floor :
    rows007.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_007_widths : ∀ c ∈ rows007, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_007_chain

theorem rowsSplit_007_nonempty : rows007 ≠ [] :=
  exactChain_ne_nil rowsSplit_007_chain

theorem rowsSplit_007_first : rows007.head?.map ReceiptCell.lo = some (293 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_007_last : rows007.getLast?.map ReceiptCell.hi = some (39 / 40 : ℚ) := by
  decide +kernel

theorem rowsSplit_007_length : rows007.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
