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

theorem rowsSplit_083_chainOK : chainOK rows083 (1737 / 320 : ℚ) (439 / 80 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_083_chain : ExactChain rows083 (1737 / 320 : ℚ) (439 / 80 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_083_chainOK)

theorem rowsSplit_083_floor :
    rows083.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_083_widths : ∀ c ∈ rows083, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_083_chain

theorem rowsSplit_083_nonempty : rows083 ≠ [] :=
  exactChain_ne_nil rowsSplit_083_chain

theorem rowsSplit_083_first : rows083.head?.map ReceiptCell.lo = some (1737 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_083_last : rows083.getLast?.map ReceiptCell.hi = some (439 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_083_length : rows083.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
