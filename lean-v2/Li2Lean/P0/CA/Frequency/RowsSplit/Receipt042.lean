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

theorem rowsSplit_042_chainOK : chainOK rows042 (479 / 160 : ℚ) (977 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_042_chain : ExactChain rows042 (479 / 160 : ℚ) (977 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_042_chainOK)

theorem rowsSplit_042_floor :
    rows042.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_042_widths : ∀ c ∈ rows042, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_042_chain

theorem rowsSplit_042_nonempty : rows042 ≠ [] :=
  exactChain_ne_nil rowsSplit_042_chain

theorem rowsSplit_042_first : rows042.head?.map ReceiptCell.lo = some (479 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_042_last : rows042.getLast?.map ReceiptCell.hi = some (977 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_042_length : rows042.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
