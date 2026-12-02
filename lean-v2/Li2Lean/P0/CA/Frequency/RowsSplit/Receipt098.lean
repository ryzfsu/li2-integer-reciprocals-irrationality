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

theorem rowsSplit_098_chainOK : chainOK rows098 (1011 / 160 : ℚ) (2041 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_098_chain : ExactChain rows098 (1011 / 160 : ℚ) (2041 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_098_chainOK)

theorem rowsSplit_098_floor :
    rows098.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_098_widths : ∀ c ∈ rows098, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_098_chain

theorem rowsSplit_098_nonempty : rows098 ≠ [] :=
  exactChain_ne_nil rowsSplit_098_chain

theorem rowsSplit_098_first : rows098.head?.map ReceiptCell.lo = some (1011 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_098_last : rows098.getLast?.map ReceiptCell.hi = some (2041 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_098_length : rows098.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
