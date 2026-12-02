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

theorem rowsSplit_020_chainOK : chainOK rows020 (27 / 16 : ℚ) (559 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_020_chain : ExactChain rows020 (27 / 16 : ℚ) (559 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_020_chainOK)

theorem rowsSplit_020_floor :
    rows020.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_020_widths : ∀ c ∈ rows020, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_020_chain

theorem rowsSplit_020_nonempty : rows020 ≠ [] :=
  exactChain_ne_nil rowsSplit_020_chain

theorem rowsSplit_020_first : rows020.head?.map ReceiptCell.lo = some (27 / 16 : ℚ) := by
  decide +kernel

theorem rowsSplit_020_last : rows020.getLast?.map ReceiptCell.hi = some (559 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_020_length : rows020.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
