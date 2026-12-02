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

theorem rowsSplit_018_chainOK : chainOK rows018 (251 / 160 : ℚ) (521 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_018_chain : ExactChain rows018 (251 / 160 : ℚ) (521 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_018_chainOK)

theorem rowsSplit_018_floor :
    rows018.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_018_widths : ∀ c ∈ rows018, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_018_chain

theorem rowsSplit_018_nonempty : rows018 ≠ [] :=
  exactChain_ne_nil rowsSplit_018_chain

theorem rowsSplit_018_first : rows018.head?.map ReceiptCell.lo = some (251 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_018_last : rows018.getLast?.map ReceiptCell.hi = some (521 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_018_length : rows018.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
