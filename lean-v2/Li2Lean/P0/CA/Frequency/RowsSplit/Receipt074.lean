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

theorem rowsSplit_074_chainOK : chainOK rows074 (783 / 160 : ℚ) (317 / 64 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_074_chain : ExactChain rows074 (783 / 160 : ℚ) (317 / 64 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_074_chainOK)

theorem rowsSplit_074_floor :
    rows074.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_074_widths : ∀ c ∈ rows074, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_074_chain

theorem rowsSplit_074_nonempty : rows074 ≠ [] :=
  exactChain_ne_nil rowsSplit_074_chain

theorem rowsSplit_074_first : rows074.head?.map ReceiptCell.lo = some (783 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_074_last : rows074.getLast?.map ReceiptCell.hi = some (317 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_074_length : rows074.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
