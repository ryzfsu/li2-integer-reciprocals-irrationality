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

theorem rowsSplit_026_chainOK : chainOK rows026 (327 / 160 : ℚ) (673 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_026_chain : ExactChain rows026 (327 / 160 : ℚ) (673 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_026_chainOK)

theorem rowsSplit_026_floor :
    rows026.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_026_widths : ∀ c ∈ rows026, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_026_chain

theorem rowsSplit_026_nonempty : rows026 ≠ [] :=
  exactChain_ne_nil rowsSplit_026_chain

theorem rowsSplit_026_first : rows026.head?.map ReceiptCell.lo = some (327 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_026_last : rows026.getLast?.map ReceiptCell.hi = some (673 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_026_length : rows026.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
