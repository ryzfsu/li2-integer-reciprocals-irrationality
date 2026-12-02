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

theorem rowsSplit_062_chainOK : chainOK rows062 (669 / 160 : ℚ) (1357 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_062_chain : ExactChain rows062 (669 / 160 : ℚ) (1357 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_062_chainOK)

theorem rowsSplit_062_floor :
    rows062.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_062_widths : ∀ c ∈ rows062, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_062_chain

theorem rowsSplit_062_nonempty : rows062 ≠ [] :=
  exactChain_ne_nil rowsSplit_062_chain

theorem rowsSplit_062_first : rows062.head?.map ReceiptCell.lo = some (669 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_062_last : rows062.getLast?.map ReceiptCell.hi = some (1357 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_062_length : rows062.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
