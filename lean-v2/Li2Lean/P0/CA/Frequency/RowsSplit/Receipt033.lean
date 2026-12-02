/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group02
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_033_chainOK : chainOK rows033 (787 / 320 : ℚ) (403 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_033_chain : ExactChain rows033 (787 / 320 : ℚ) (403 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_033_chainOK)

theorem rowsSplit_033_floor :
    rows033.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_033_widths : ∀ c ∈ rows033, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_033_chain

theorem rowsSplit_033_nonempty : rows033 ≠ [] :=
  exactChain_ne_nil rowsSplit_033_chain

theorem rowsSplit_033_first : rows033.head?.map ReceiptCell.lo = some (787 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_033_last : rows033.getLast?.map ReceiptCell.hi = some (403 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_033_length : rows033.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
