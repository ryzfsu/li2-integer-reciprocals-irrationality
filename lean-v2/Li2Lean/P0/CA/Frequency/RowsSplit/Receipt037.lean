/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group02
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_037_chainOK : chainOK rows037 (863 / 320 : ℚ) (441 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_037_chain : ExactChain rows037 (863 / 320 : ℚ) (441 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_037_chainOK)

theorem rowsSplit_037_floor :
    rows037.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_037_widths : ∀ c ∈ rows037, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_037_chain

theorem rowsSplit_037_nonempty : rows037 ≠ [] :=
  exactChain_ne_nil rowsSplit_037_chain

theorem rowsSplit_037_first : rows037.head?.map ReceiptCell.lo = some (863 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_037_last : rows037.getLast?.map ReceiptCell.hi = some (441 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_037_length : rows037.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
