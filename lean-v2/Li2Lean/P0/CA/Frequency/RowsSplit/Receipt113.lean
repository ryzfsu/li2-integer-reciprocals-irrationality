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

theorem rowsSplit_113_chainOK : chainOK rows113 (2307 / 320 : ℚ) (1163 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_113_chain : ExactChain rows113 (2307 / 320 : ℚ) (1163 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_113_chainOK)

theorem rowsSplit_113_floor :
    rows113.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_113_widths : ∀ c ∈ rows113, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_113_chain

theorem rowsSplit_113_nonempty : rows113 ≠ [] :=
  exactChain_ne_nil rowsSplit_113_chain

theorem rowsSplit_113_first : rows113.head?.map ReceiptCell.lo = some (2307 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_113_last : rows113.getLast?.map ReceiptCell.hi = some (1163 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_113_length : rows113.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
