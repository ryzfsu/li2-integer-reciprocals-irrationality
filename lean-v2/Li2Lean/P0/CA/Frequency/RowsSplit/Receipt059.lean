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

theorem rowsSplit_059_chainOK : chainOK rows059 (1281 / 320 : ℚ) (65 / 16 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_059_chain : ExactChain rows059 (1281 / 320 : ℚ) (65 / 16 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_059_chainOK)

theorem rowsSplit_059_floor :
    rows059.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_059_widths : ∀ c ∈ rows059, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_059_chain

theorem rowsSplit_059_nonempty : rows059 ≠ [] :=
  exactChain_ne_nil rowsSplit_059_chain

theorem rowsSplit_059_first : rows059.head?.map ReceiptCell.lo = some (1281 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_059_last : rows059.getLast?.map ReceiptCell.hi = some (65 / 16 : ℚ) := by
  decide +kernel

theorem rowsSplit_059_length : rows059.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
