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

theorem rowsSplit_078_chainOK : chainOK rows078 (821 / 160 : ℚ) (1661 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_078_chain : ExactChain rows078 (821 / 160 : ℚ) (1661 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_078_chainOK)

theorem rowsSplit_078_floor :
    rows078.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_078_widths : ∀ c ∈ rows078, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_078_chain

theorem rowsSplit_078_nonempty : rows078 ≠ [] :=
  exactChain_ne_nil rowsSplit_078_chain

theorem rowsSplit_078_first : rows078.head?.map ReceiptCell.lo = some (821 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_078_last : rows078.getLast?.map ReceiptCell.hi = some (1661 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_078_length : rows078.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
