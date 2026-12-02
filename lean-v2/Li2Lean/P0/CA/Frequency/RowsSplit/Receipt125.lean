/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group07
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_125_chainOK : chainOK rows125 (507 / 64 : ℚ) (1277 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_125_chain : ExactChain rows125 (507 / 64 : ℚ) (1277 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_125_chainOK)

theorem rowsSplit_125_floor :
    rows125.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_125_widths : ∀ c ∈ rows125, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_125_chain

theorem rowsSplit_125_nonempty : rows125 ≠ [] :=
  exactChain_ne_nil rowsSplit_125_chain

theorem rowsSplit_125_first : rows125.head?.map ReceiptCell.lo = some (507 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_125_last : rows125.getLast?.map ReceiptCell.hi = some (1277 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_125_length : rows125.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
