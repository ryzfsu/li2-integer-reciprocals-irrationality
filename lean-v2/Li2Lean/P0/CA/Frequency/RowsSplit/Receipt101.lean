/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group06
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_101_chainOK : chainOK rows101 (2079 / 320 : ℚ) (1049 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_101_chain : ExactChain rows101 (2079 / 320 : ℚ) (1049 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_101_chainOK)

theorem rowsSplit_101_floor :
    rows101.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_101_widths : ∀ c ∈ rows101, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_101_chain

theorem rowsSplit_101_nonempty : rows101 ≠ [] :=
  exactChain_ne_nil rowsSplit_101_chain

theorem rowsSplit_101_first : rows101.head?.map ReceiptCell.lo = some (2079 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_101_last : rows101.getLast?.map ReceiptCell.hi = some (1049 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_101_length : rows101.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
