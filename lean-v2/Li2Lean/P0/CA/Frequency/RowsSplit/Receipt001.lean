/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group00
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_001_chainOK : chainOK rows001 (179 / 320 : ℚ) (99 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_001_chain : ExactChain rows001 (179 / 320 : ℚ) (99 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_001_chainOK)

theorem rowsSplit_001_floor :
    rows001.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_001_widths : ∀ c ∈ rows001, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_001_chain

theorem rowsSplit_001_nonempty : rows001 ≠ [] :=
  exactChain_ne_nil rowsSplit_001_chain

theorem rowsSplit_001_first : rows001.head?.map ReceiptCell.lo = some (179 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_001_last : rows001.getLast?.map ReceiptCell.hi = some (99 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_001_length : rows001.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
