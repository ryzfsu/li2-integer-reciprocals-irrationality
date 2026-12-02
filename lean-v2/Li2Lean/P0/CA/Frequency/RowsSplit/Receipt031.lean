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

theorem rowsSplit_031_chainOK : chainOK rows031 (749 / 320 : ℚ) (12 / 5 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_031_chain : ExactChain rows031 (749 / 320 : ℚ) (12 / 5 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_031_chainOK)

theorem rowsSplit_031_floor :
    rows031.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_031_widths : ∀ c ∈ rows031, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_031_chain

theorem rowsSplit_031_nonempty : rows031 ≠ [] :=
  exactChain_ne_nil rowsSplit_031_chain

theorem rowsSplit_031_first : rows031.head?.map ReceiptCell.lo = some (749 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_031_last : rows031.getLast?.map ReceiptCell.hi = some (12 / 5 : ℚ) := by
  decide +kernel

theorem rowsSplit_031_length : rows031.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
