/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group03
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_053_chainOK : chainOK rows053 (1167 / 320 : ℚ) (593 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_053_chain : ExactChain rows053 (1167 / 320 : ℚ) (593 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_053_chainOK)

theorem rowsSplit_053_floor :
    rows053.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_053_widths : ∀ c ∈ rows053, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_053_chain

theorem rowsSplit_053_nonempty : rows053 ≠ [] :=
  exactChain_ne_nil rowsSplit_053_chain

theorem rowsSplit_053_first : rows053.head?.map ReceiptCell.lo = some (1167 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_053_last : rows053.getLast?.map ReceiptCell.hi = some (593 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_053_length : rows053.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
