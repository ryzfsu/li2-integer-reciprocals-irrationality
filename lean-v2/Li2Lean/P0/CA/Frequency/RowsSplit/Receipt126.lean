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

theorem rowsSplit_126_chainOK : chainOK rows126 (1277 / 160 : ℚ) (2573 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_126_chain : ExactChain rows126 (1277 / 160 : ℚ) (2573 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_126_chainOK)

theorem rowsSplit_126_floor :
    rows126.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_126_widths : ∀ c ∈ rows126, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_126_chain

theorem rowsSplit_126_nonempty : rows126 ≠ [] :=
  exactChain_ne_nil rowsSplit_126_chain

theorem rowsSplit_126_first : rows126.head?.map ReceiptCell.lo = some (1277 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_126_last : rows126.getLast?.map ReceiptCell.hi = some (2573 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_126_length : rows126.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
