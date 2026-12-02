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

theorem rowsSplit_012_chainOK : chainOK rows012 (97 / 80 : ℚ) (407 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_012_chain : ExactChain rows012 (97 / 80 : ℚ) (407 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_012_chainOK)

theorem rowsSplit_012_floor :
    rows012.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_012_widths : ∀ c ∈ rows012, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_012_chain

theorem rowsSplit_012_nonempty : rows012 ≠ [] :=
  exactChain_ne_nil rowsSplit_012_chain

theorem rowsSplit_012_first : rows012.head?.map ReceiptCell.lo = some (97 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_012_last : rows012.getLast?.map ReceiptCell.hi = some (407 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_012_length : rows012.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
