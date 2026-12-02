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

theorem rowsSplit_057_chainOK : chainOK rows057 (1243 / 320 : ℚ) (631 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_057_chain : ExactChain rows057 (1243 / 320 : ℚ) (631 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_057_chainOK)

theorem rowsSplit_057_floor :
    rows057.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_057_widths : ∀ c ∈ rows057, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_057_chain

theorem rowsSplit_057_nonempty : rows057 ≠ [] :=
  exactChain_ne_nil rowsSplit_057_chain

theorem rowsSplit_057_first : rows057.head?.map ReceiptCell.lo = some (1243 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_057_last : rows057.getLast?.map ReceiptCell.hi = some (631 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_057_length : rows057.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
