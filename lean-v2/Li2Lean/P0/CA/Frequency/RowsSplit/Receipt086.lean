/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group05
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_086_chainOK : chainOK rows086 (897 / 160 : ℚ) (1813 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_086_chain : ExactChain rows086 (897 / 160 : ℚ) (1813 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_086_chainOK)

theorem rowsSplit_086_floor :
    rows086.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_086_widths : ∀ c ∈ rows086, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_086_chain

theorem rowsSplit_086_nonempty : rows086 ≠ [] :=
  exactChain_ne_nil rowsSplit_086_chain

theorem rowsSplit_086_first : rows086.head?.map ReceiptCell.lo = some (897 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_086_last : rows086.getLast?.map ReceiptCell.hi = some (1813 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_086_length : rows086.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
