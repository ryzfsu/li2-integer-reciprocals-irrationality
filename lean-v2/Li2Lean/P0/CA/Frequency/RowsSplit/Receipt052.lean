/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group03
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_052_chainOK : chainOK rows052 (287 / 80 : ℚ) (1167 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_052_chain : ExactChain rows052 (287 / 80 : ℚ) (1167 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_052_chainOK)

theorem rowsSplit_052_floor :
    rows052.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_052_widths : ∀ c ∈ rows052, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_052_chain

theorem rowsSplit_052_nonempty : rows052 ≠ [] :=
  exactChain_ne_nil rowsSplit_052_chain

theorem rowsSplit_052_first : rows052.head?.map ReceiptCell.lo = some (287 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_052_last : rows052.getLast?.map ReceiptCell.hi = some (1167 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_052_length : rows052.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
