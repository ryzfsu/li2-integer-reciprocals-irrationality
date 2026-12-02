/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group05
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_089_chainOK : chainOK rows089 (1851 / 320 : ℚ) (187 / 32 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_089_chain : ExactChain rows089 (1851 / 320 : ℚ) (187 / 32 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_089_chainOK)

theorem rowsSplit_089_floor :
    rows089.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_089_widths : ∀ c ∈ rows089, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_089_chain

theorem rowsSplit_089_nonempty : rows089 ≠ [] :=
  exactChain_ne_nil rowsSplit_089_chain

theorem rowsSplit_089_first : rows089.head?.map ReceiptCell.lo = some (1851 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_089_last : rows089.getLast?.map ReceiptCell.hi = some (187 / 32 : ℚ) := by
  decide +kernel

theorem rowsSplit_089_length : rows089.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
