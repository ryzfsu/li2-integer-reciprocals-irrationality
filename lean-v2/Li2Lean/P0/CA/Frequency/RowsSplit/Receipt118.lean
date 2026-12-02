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

theorem rowsSplit_118_chainOK : chainOK rows118 (1201 / 160 : ℚ) (2421 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_118_chain : ExactChain rows118 (1201 / 160 : ℚ) (2421 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_118_chainOK)

theorem rowsSplit_118_floor :
    rows118.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_118_widths : ∀ c ∈ rows118, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_118_chain

theorem rowsSplit_118_nonempty : rows118 ≠ [] :=
  exactChain_ne_nil rowsSplit_118_chain

theorem rowsSplit_118_first : rows118.head?.map ReceiptCell.lo = some (1201 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_118_last : rows118.getLast?.map ReceiptCell.hi = some (2421 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_118_length : rows118.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
