/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group04
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_066_chainOK : chainOK rows066 (707 / 160 : ℚ) (1433 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_066_chain : ExactChain rows066 (707 / 160 : ℚ) (1433 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_066_chainOK)

theorem rowsSplit_066_floor :
    rows066.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_066_widths : ∀ c ∈ rows066, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_066_chain

theorem rowsSplit_066_nonempty : rows066 ≠ [] :=
  exactChain_ne_nil rowsSplit_066_chain

theorem rowsSplit_066_first : rows066.head?.map ReceiptCell.lo = some (707 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_066_last : rows066.getLast?.map ReceiptCell.hi = some (1433 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_066_length : rows066.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
