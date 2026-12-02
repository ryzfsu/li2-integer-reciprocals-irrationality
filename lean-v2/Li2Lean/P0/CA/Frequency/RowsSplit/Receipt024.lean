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

theorem rowsSplit_024_chainOK : chainOK rows024 (77 / 40 : ℚ) (127 / 64 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_024_chain : ExactChain rows024 (77 / 40 : ℚ) (127 / 64 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_024_chainOK)

theorem rowsSplit_024_floor :
    rows024.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_024_widths : ∀ c ∈ rows024, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_024_chain

theorem rowsSplit_024_nonempty : rows024 ≠ [] :=
  exactChain_ne_nil rowsSplit_024_chain

theorem rowsSplit_024_first : rows024.head?.map ReceiptCell.lo = some (77 / 40 : ℚ) := by
  decide +kernel

theorem rowsSplit_024_last : rows024.getLast?.map ReceiptCell.hi = some (127 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_024_length : rows024.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
