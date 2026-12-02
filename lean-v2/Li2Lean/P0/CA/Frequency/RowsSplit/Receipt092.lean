/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group05
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_092_chainOK : chainOK rows092 (477 / 80 : ℚ) (1927 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_092_chain : ExactChain rows092 (477 / 80 : ℚ) (1927 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_092_chainOK)

theorem rowsSplit_092_floor :
    rows092.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_092_widths : ∀ c ∈ rows092, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_092_chain

theorem rowsSplit_092_nonempty : rows092 ≠ [] :=
  exactChain_ne_nil rowsSplit_092_chain

theorem rowsSplit_092_first : rows092.head?.map ReceiptCell.lo = some (477 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_092_last : rows092.getLast?.map ReceiptCell.hi = some (1927 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_092_length : rows092.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
