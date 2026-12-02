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

theorem rowsSplit_030_chainOK : chainOK rows030 (73 / 32 : ℚ) (749 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_030_chain : ExactChain rows030 (73 / 32 : ℚ) (749 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_030_chainOK)

theorem rowsSplit_030_floor :
    rows030.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_030_widths : ∀ c ∈ rows030, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_030_chain

theorem rowsSplit_030_nonempty : rows030 ≠ [] :=
  exactChain_ne_nil rowsSplit_030_chain

theorem rowsSplit_030_first : rows030.head?.map ReceiptCell.lo = some (73 / 32 : ℚ) := by
  decide +kernel

theorem rowsSplit_030_last : rows030.getLast?.map ReceiptCell.hi = some (749 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_030_length : rows030.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
