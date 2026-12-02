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

theorem rowsSplit_004_chainOK : chainOK rows004 (59 / 80 : ℚ) (51 / 64 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_004_chain : ExactChain rows004 (59 / 80 : ℚ) (51 / 64 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_004_chainOK)

theorem rowsSplit_004_floor :
    rows004.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_004_widths : ∀ c ∈ rows004, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_004_chain

theorem rowsSplit_004_nonempty : rows004 ≠ [] :=
  exactChain_ne_nil rowsSplit_004_chain

theorem rowsSplit_004_first : rows004.head?.map ReceiptCell.lo = some (59 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_004_last : rows004.getLast?.map ReceiptCell.hi = some (51 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_004_length : rows004.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
