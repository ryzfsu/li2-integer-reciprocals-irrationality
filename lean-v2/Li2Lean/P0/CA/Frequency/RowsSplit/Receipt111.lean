/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group06
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_111_chainOK : chainOK rows111 (2269 / 320 : ℚ) (143 / 20 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_111_chain : ExactChain rows111 (2269 / 320 : ℚ) (143 / 20 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_111_chainOK)

theorem rowsSplit_111_floor :
    rows111.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_111_widths : ∀ c ∈ rows111, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_111_chain

theorem rowsSplit_111_nonempty : rows111 ≠ [] :=
  exactChain_ne_nil rowsSplit_111_chain

theorem rowsSplit_111_first : rows111.head?.map ReceiptCell.lo = some (2269 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_111_last : rows111.getLast?.map ReceiptCell.hi = some (143 / 20 : ℚ) := by
  decide +kernel

theorem rowsSplit_111_length : rows111.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
