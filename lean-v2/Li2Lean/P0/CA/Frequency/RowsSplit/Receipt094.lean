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

theorem rowsSplit_094_chainOK : chainOK rows094 (973 / 160 : ℚ) (393 / 64 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_094_chain : ExactChain rows094 (973 / 160 : ℚ) (393 / 64 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_094_chainOK)

theorem rowsSplit_094_floor :
    rows094.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_094_widths : ∀ c ∈ rows094, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_094_chain

theorem rowsSplit_094_nonempty : rows094 ≠ [] :=
  exactChain_ne_nil rowsSplit_094_chain

theorem rowsSplit_094_first : rows094.head?.map ReceiptCell.lo = some (973 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_094_last : rows094.getLast?.map ReceiptCell.hi = some (393 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_094_length : rows094.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
