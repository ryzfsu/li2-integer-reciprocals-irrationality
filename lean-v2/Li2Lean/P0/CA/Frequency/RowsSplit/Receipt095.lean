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

theorem rowsSplit_095_chainOK : chainOK rows095 (393 / 64 : ℚ) (31 / 5 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_095_chain : ExactChain rows095 (393 / 64 : ℚ) (31 / 5 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_095_chainOK)

theorem rowsSplit_095_floor :
    rows095.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_095_widths : ∀ c ∈ rows095, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_095_chain

theorem rowsSplit_095_nonempty : rows095 ≠ [] :=
  exactChain_ne_nil rowsSplit_095_chain

theorem rowsSplit_095_first : rows095.head?.map ReceiptCell.lo = some (393 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_095_last : rows095.getLast?.map ReceiptCell.hi = some (31 / 5 : ℚ) := by
  decide +kernel

theorem rowsSplit_095_length : rows095.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
