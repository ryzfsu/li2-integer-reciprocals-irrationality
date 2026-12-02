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

theorem rowsSplit_015_chainOK : chainOK rows015 (89 / 64 : ℚ) (29 / 20 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_015_chain : ExactChain rows015 (89 / 64 : ℚ) (29 / 20 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_015_chainOK)

theorem rowsSplit_015_floor :
    rows015.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_015_widths : ∀ c ∈ rows015, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_015_chain

theorem rowsSplit_015_nonempty : rows015 ≠ [] :=
  exactChain_ne_nil rowsSplit_015_chain

theorem rowsSplit_015_first : rows015.head?.map ReceiptCell.lo = some (89 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_015_last : rows015.getLast?.map ReceiptCell.hi = some (29 / 20 : ℚ) := by
  decide +kernel

theorem rowsSplit_015_length : rows015.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
