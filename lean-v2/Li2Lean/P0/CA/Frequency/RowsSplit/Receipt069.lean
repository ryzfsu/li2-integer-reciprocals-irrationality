/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group04
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_069_chainOK : chainOK rows069 (1471 / 320 : ℚ) (149 / 32 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_069_chain : ExactChain rows069 (1471 / 320 : ℚ) (149 / 32 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_069_chainOK)

theorem rowsSplit_069_floor :
    rows069.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_069_widths : ∀ c ∈ rows069, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_069_chain

theorem rowsSplit_069_nonempty : rows069 ≠ [] :=
  exactChain_ne_nil rowsSplit_069_chain

theorem rowsSplit_069_first : rows069.head?.map ReceiptCell.lo = some (1471 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_069_last : rows069.getLast?.map ReceiptCell.hi = some (149 / 32 : ℚ) := by
  decide +kernel

theorem rowsSplit_069_length : rows069.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
