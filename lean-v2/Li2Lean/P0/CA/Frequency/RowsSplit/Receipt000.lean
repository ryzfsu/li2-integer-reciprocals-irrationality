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

theorem rowsSplit_000_chainOK : chainOK rows000 (1 / 2 : ℚ) (179 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_000_chain : ExactChain rows000 (1 / 2 : ℚ) (179 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_000_chainOK)

theorem rowsSplit_000_floor :
    rows000.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_000_widths : ∀ c ∈ rows000, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_000_chain

theorem rowsSplit_000_nonempty : rows000 ≠ [] :=
  exactChain_ne_nil rowsSplit_000_chain

theorem rowsSplit_000_first : rows000.head?.map ReceiptCell.lo = some (1 / 2 : ℚ) := by
  decide +kernel

theorem rowsSplit_000_last : rows000.getLast?.map ReceiptCell.hi = some (179 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_000_length : rows000.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
