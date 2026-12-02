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

theorem rowsSplit_127_chainOK : chainOK rows127 (2573 / 320 : ℚ) (81 / 10 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_127_chain : ExactChain rows127 (2573 / 320 : ℚ) (81 / 10 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_127_chainOK)

theorem rowsSplit_127_floor :
    rows127.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_127_widths : ∀ c ∈ rows127, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_127_chain

theorem rowsSplit_127_nonempty : rows127 ≠ [] :=
  exactChain_ne_nil rowsSplit_127_chain

theorem rowsSplit_127_first : rows127.head?.map ReceiptCell.lo = some (2573 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_127_last : rows127.getLast?.map ReceiptCell.hi = some (81 / 10 : ℚ) := by
  decide +kernel

theorem rowsSplit_127_length : rows127.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
