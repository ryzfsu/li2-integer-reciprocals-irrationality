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

theorem rowsSplit_096_chainOK : chainOK rows096 (31 / 5 : ℚ) (2003 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_096_chain : ExactChain rows096 (31 / 5 : ℚ) (2003 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_096_chainOK)

theorem rowsSplit_096_floor :
    rows096.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_096_widths : ∀ c ∈ rows096, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_096_chain

theorem rowsSplit_096_nonempty : rows096 ≠ [] :=
  exactChain_ne_nil rowsSplit_096_chain

theorem rowsSplit_096_first : rows096.head?.map ReceiptCell.lo = some (31 / 5 : ℚ) := by
  decide +kernel

theorem rowsSplit_096_last : rows096.getLast?.map ReceiptCell.hi = some (2003 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_096_length : rows096.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
