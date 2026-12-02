/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group00
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_005_chainOK : chainOK rows005 (51 / 64 : ℚ) (137 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_005_chain : ExactChain rows005 (51 / 64 : ℚ) (137 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_005_chainOK)

theorem rowsSplit_005_floor :
    rows005.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_005_widths : ∀ c ∈ rows005, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_005_chain

theorem rowsSplit_005_nonempty : rows005 ≠ [] :=
  exactChain_ne_nil rowsSplit_005_chain

theorem rowsSplit_005_first : rows005.head?.map ReceiptCell.lo = some (51 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_005_last : rows005.getLast?.map ReceiptCell.hi = some (137 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_005_length : rows005.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
