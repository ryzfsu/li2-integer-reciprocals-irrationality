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

theorem rowsSplit_065_chainOK : chainOK rows065 (279 / 64 : ℚ) (707 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_065_chain : ExactChain rows065 (279 / 64 : ℚ) (707 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_065_chainOK)

theorem rowsSplit_065_floor :
    rows065.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_065_widths : ∀ c ∈ rows065, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_065_chain

theorem rowsSplit_065_nonempty : rows065 ≠ [] :=
  exactChain_ne_nil rowsSplit_065_chain

theorem rowsSplit_065_first : rows065.head?.map ReceiptCell.lo = some (279 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_065_last : rows065.getLast?.map ReceiptCell.hi = some (707 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_065_length : rows065.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
