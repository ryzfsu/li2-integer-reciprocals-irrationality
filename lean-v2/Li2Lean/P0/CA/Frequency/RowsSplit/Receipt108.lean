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

theorem rowsSplit_108_chainOK : chainOK rows108 (553 / 80 : ℚ) (2231 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_108_chain : ExactChain rows108 (553 / 80 : ℚ) (2231 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_108_chainOK)

theorem rowsSplit_108_floor :
    rows108.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_108_widths : ∀ c ∈ rows108, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_108_chain

theorem rowsSplit_108_nonempty : rows108 ≠ [] :=
  exactChain_ne_nil rowsSplit_108_chain

theorem rowsSplit_108_first : rows108.head?.map ReceiptCell.lo = some (553 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_108_last : rows108.getLast?.map ReceiptCell.hi = some (2231 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_108_length : rows108.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
