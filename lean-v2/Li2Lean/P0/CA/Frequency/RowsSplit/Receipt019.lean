/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group01
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_019_chainOK : chainOK rows019 (521 / 320 : ℚ) (27 / 16 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_019_chain : ExactChain rows019 (521 / 320 : ℚ) (27 / 16 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_019_chainOK)

theorem rowsSplit_019_floor :
    rows019.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_019_widths : ∀ c ∈ rows019, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_019_chain

theorem rowsSplit_019_nonempty : rows019 ≠ [] :=
  exactChain_ne_nil rowsSplit_019_chain

theorem rowsSplit_019_first : rows019.head?.map ReceiptCell.lo = some (521 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_019_last : rows019.getLast?.map ReceiptCell.hi = some (27 / 16 : ℚ) := by
  decide +kernel

theorem rowsSplit_019_length : rows019.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
