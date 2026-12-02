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

theorem rowsSplit_051_chainOK : chainOK rows051 (1129 / 320 : ℚ) (287 / 80 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_051_chain : ExactChain rows051 (1129 / 320 : ℚ) (287 / 80 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_051_chainOK)

theorem rowsSplit_051_floor :
    rows051.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_051_widths : ∀ c ∈ rows051, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_051_chain

theorem rowsSplit_051_nonempty : rows051 ≠ [] :=
  exactChain_ne_nil rowsSplit_051_chain

theorem rowsSplit_051_first : rows051.head?.map ReceiptCell.lo = some (1129 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_051_last : rows051.getLast?.map ReceiptCell.hi = some (287 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_051_length : rows051.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
