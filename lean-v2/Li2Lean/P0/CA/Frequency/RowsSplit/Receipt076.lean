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

theorem rowsSplit_076_chainOK : chainOK rows076 (401 / 80 : ℚ) (1623 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_076_chain : ExactChain rows076 (401 / 80 : ℚ) (1623 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_076_chainOK)

theorem rowsSplit_076_floor :
    rows076.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_076_widths : ∀ c ∈ rows076, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_076_chain

theorem rowsSplit_076_nonempty : rows076 ≠ [] :=
  exactChain_ne_nil rowsSplit_076_chain

theorem rowsSplit_076_first : rows076.head?.map ReceiptCell.lo = some (401 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_076_last : rows076.getLast?.map ReceiptCell.hi = some (1623 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_076_length : rows076.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
