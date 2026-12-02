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

theorem rowsSplit_115_chainOK : chainOK rows115 (469 / 64 : ℚ) (591 / 80 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_115_chain : ExactChain rows115 (469 / 64 : ℚ) (591 / 80 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_115_chainOK)

theorem rowsSplit_115_floor :
    rows115.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_115_widths : ∀ c ∈ rows115, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_115_chain

theorem rowsSplit_115_nonempty : rows115 ≠ [] :=
  exactChain_ne_nil rowsSplit_115_chain

theorem rowsSplit_115_first : rows115.head?.map ReceiptCell.lo = some (469 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_115_last : rows115.getLast?.map ReceiptCell.hi = some (591 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_115_length : rows115.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
