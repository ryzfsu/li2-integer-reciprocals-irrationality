/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group01
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_025_chainOK : chainOK rows025 (127 / 64 : ℚ) (327 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_025_chain : ExactChain rows025 (127 / 64 : ℚ) (327 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_025_chainOK)

theorem rowsSplit_025_floor :
    rows025.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_025_widths : ∀ c ∈ rows025, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_025_chain

theorem rowsSplit_025_nonempty : rows025 ≠ [] :=
  exactChain_ne_nil rowsSplit_025_chain

theorem rowsSplit_025_first : rows025.head?.map ReceiptCell.lo = some (127 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_025_last : rows025.getLast?.map ReceiptCell.hi = some (327 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_025_length : rows025.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
