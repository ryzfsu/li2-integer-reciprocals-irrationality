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

theorem rowsSplit_081_chainOK : chainOK rows081 (1699 / 320 : ℚ) (859 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_081_chain : ExactChain rows081 (1699 / 320 : ℚ) (859 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_081_chainOK)

theorem rowsSplit_081_floor :
    rows081.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_081_widths : ∀ c ∈ rows081, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_081_chain

theorem rowsSplit_081_nonempty : rows081 ≠ [] :=
  exactChain_ne_nil rowsSplit_081_chain

theorem rowsSplit_081_first : rows081.head?.map ReceiptCell.lo = some (1699 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_081_last : rows081.getLast?.map ReceiptCell.hi = some (859 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_081_length : rows081.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
