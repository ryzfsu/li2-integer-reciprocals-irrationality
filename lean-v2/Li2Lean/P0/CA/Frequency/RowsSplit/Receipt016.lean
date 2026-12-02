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

theorem rowsSplit_016_chainOK : chainOK rows016 (29 / 20 : ℚ) (483 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_016_chain : ExactChain rows016 (29 / 20 : ℚ) (483 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_016_chainOK)

theorem rowsSplit_016_floor :
    rows016.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_016_widths : ∀ c ∈ rows016, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_016_chain

theorem rowsSplit_016_nonempty : rows016 ≠ [] :=
  exactChain_ne_nil rowsSplit_016_chain

theorem rowsSplit_016_first : rows016.head?.map ReceiptCell.lo = some (29 / 20 : ℚ) := by
  decide +kernel

theorem rowsSplit_016_last : rows016.getLast?.map ReceiptCell.hi = some (483 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_016_length : rows016.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
