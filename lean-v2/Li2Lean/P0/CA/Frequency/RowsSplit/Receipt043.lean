/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group02
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_043_chainOK : chainOK rows043 (977 / 320 : ℚ) (249 / 80 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_043_chain : ExactChain rows043 (977 / 320 : ℚ) (249 / 80 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_043_chainOK)

theorem rowsSplit_043_floor :
    rows043.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_043_widths : ∀ c ∈ rows043, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_043_chain

theorem rowsSplit_043_nonempty : rows043 ≠ [] :=
  exactChain_ne_nil rowsSplit_043_chain

theorem rowsSplit_043_first : rows043.head?.map ReceiptCell.lo = some (977 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_043_last : rows043.getLast?.map ReceiptCell.hi = some (249 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_043_length : rows043.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
