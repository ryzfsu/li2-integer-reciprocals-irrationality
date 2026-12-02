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

theorem rowsSplit_093_chainOK : chainOK rows093 (1927 / 320 : ℚ) (973 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_093_chain : ExactChain rows093 (1927 / 320 : ℚ) (973 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_093_chainOK)

theorem rowsSplit_093_floor :
    rows093.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_093_widths : ∀ c ∈ rows093, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_093_chain

theorem rowsSplit_093_nonempty : rows093 ≠ [] :=
  exactChain_ne_nil rowsSplit_093_chain

theorem rowsSplit_093_first : rows093.head?.map ReceiptCell.lo = some (1927 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_093_last : rows093.getLast?.map ReceiptCell.hi = some (973 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_093_length : rows093.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
