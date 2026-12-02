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

theorem rowsSplit_114_chainOK : chainOK rows114 (1163 / 160 : ℚ) (469 / 64 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_114_chain : ExactChain rows114 (1163 / 160 : ℚ) (469 / 64 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_114_chainOK)

theorem rowsSplit_114_floor :
    rows114.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_114_widths : ∀ c ∈ rows114, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_114_chain

theorem rowsSplit_114_nonempty : rows114 ≠ [] :=
  exactChain_ne_nil rowsSplit_114_chain

theorem rowsSplit_114_first : rows114.head?.map ReceiptCell.lo = some (1163 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_114_last : rows114.getLast?.map ReceiptCell.hi = some (469 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_114_length : rows114.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
