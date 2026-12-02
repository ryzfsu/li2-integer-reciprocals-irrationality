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

theorem rowsSplit_119_chainOK : chainOK rows119 (2421 / 320 : ℚ) (61 / 8 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_119_chain : ExactChain rows119 (2421 / 320 : ℚ) (61 / 8 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_119_chainOK)

theorem rowsSplit_119_floor :
    rows119.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_119_widths : ∀ c ∈ rows119, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_119_chain

theorem rowsSplit_119_nonempty : rows119 ≠ [] :=
  exactChain_ne_nil rowsSplit_119_chain

theorem rowsSplit_119_first : rows119.head?.map ReceiptCell.lo = some (2421 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_119_last : rows119.getLast?.map ReceiptCell.hi = some (61 / 8 : ℚ) := by
  decide +kernel

theorem rowsSplit_119_length : rows119.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
