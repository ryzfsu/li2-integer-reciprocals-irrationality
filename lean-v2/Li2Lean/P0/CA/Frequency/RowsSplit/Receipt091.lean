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

theorem rowsSplit_091_chainOK : chainOK rows091 (1889 / 320 : ℚ) (477 / 80 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_091_chain : ExactChain rows091 (1889 / 320 : ℚ) (477 / 80 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_091_chainOK)

theorem rowsSplit_091_floor :
    rows091.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_091_widths : ∀ c ∈ rows091, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_091_chain

theorem rowsSplit_091_nonempty : rows091 ≠ [] :=
  exactChain_ne_nil rowsSplit_091_chain

theorem rowsSplit_091_first : rows091.head?.map ReceiptCell.lo = some (1889 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_091_last : rows091.getLast?.map ReceiptCell.hi = some (477 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_091_length : rows091.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
