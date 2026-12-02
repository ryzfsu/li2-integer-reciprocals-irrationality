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

theorem rowsSplit_044_chainOK : chainOK rows044 (249 / 80 : ℚ) (203 / 64 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_044_chain : ExactChain rows044 (249 / 80 : ℚ) (203 / 64 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_044_chainOK)

theorem rowsSplit_044_floor :
    rows044.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_044_widths : ∀ c ∈ rows044, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_044_chain

theorem rowsSplit_044_nonempty : rows044 ≠ [] :=
  exactChain_ne_nil rowsSplit_044_chain

theorem rowsSplit_044_first : rows044.head?.map ReceiptCell.lo = some (249 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_044_last : rows044.getLast?.map ReceiptCell.hi = some (203 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_044_length : rows044.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
