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

theorem rowsSplit_027_chainOK : chainOK rows027 (673 / 320 : ℚ) (173 / 80 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_027_chain : ExactChain rows027 (673 / 320 : ℚ) (173 / 80 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_027_chainOK)

theorem rowsSplit_027_floor :
    rows027.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_027_widths : ∀ c ∈ rows027, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_027_chain

theorem rowsSplit_027_nonempty : rows027 ≠ [] :=
  exactChain_ne_nil rowsSplit_027_chain

theorem rowsSplit_027_first : rows027.head?.map ReceiptCell.lo = some (673 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_027_last : rows027.getLast?.map ReceiptCell.hi = some (173 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_027_length : rows027.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
