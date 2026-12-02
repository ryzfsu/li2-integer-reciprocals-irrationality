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

theorem rowsSplit_023_chainOK : chainOK rows023 (597 / 320 : ℚ) (77 / 40 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_023_chain : ExactChain rows023 (597 / 320 : ℚ) (77 / 40 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_023_chainOK)

theorem rowsSplit_023_floor :
    rows023.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_023_widths : ∀ c ∈ rows023, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_023_chain

theorem rowsSplit_023_nonempty : rows023 ≠ [] :=
  exactChain_ne_nil rowsSplit_023_chain

theorem rowsSplit_023_first : rows023.head?.map ReceiptCell.lo = some (597 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_023_last : rows023.getLast?.map ReceiptCell.hi = some (77 / 40 : ℚ) := by
  decide +kernel

theorem rowsSplit_023_length : rows023.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
