/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group07
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_124_chainOK : chainOK rows124 (629 / 80 : ℚ) (507 / 64 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_124_chain : ExactChain rows124 (629 / 80 : ℚ) (507 / 64 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_124_chainOK)

theorem rowsSplit_124_floor :
    rows124.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_124_widths : ∀ c ∈ rows124, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_124_chain

theorem rowsSplit_124_nonempty : rows124 ≠ [] :=
  exactChain_ne_nil rowsSplit_124_chain

theorem rowsSplit_124_first : rows124.head?.map ReceiptCell.lo = some (629 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_124_last : rows124.getLast?.map ReceiptCell.hi = some (507 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_124_length : rows124.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
