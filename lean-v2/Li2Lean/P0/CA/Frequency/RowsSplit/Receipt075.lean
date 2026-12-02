/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group04
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_075_chainOK : chainOK rows075 (317 / 64 : ℚ) (401 / 80 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_075_chain : ExactChain rows075 (317 / 64 : ℚ) (401 / 80 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_075_chainOK)

theorem rowsSplit_075_floor :
    rows075.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_075_widths : ∀ c ∈ rows075, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_075_chain

theorem rowsSplit_075_nonempty : rows075 ≠ [] :=
  exactChain_ne_nil rowsSplit_075_chain

theorem rowsSplit_075_first : rows075.head?.map ReceiptCell.lo = some (317 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_075_last : rows075.getLast?.map ReceiptCell.hi = some (401 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_075_length : rows075.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
