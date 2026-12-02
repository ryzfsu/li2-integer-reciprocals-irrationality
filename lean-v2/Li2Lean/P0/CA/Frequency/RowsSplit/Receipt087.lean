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

theorem rowsSplit_087_chainOK : chainOK rows087 (1813 / 320 : ℚ) (229 / 40 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_087_chain : ExactChain rows087 (1813 / 320 : ℚ) (229 / 40 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_087_chainOK)

theorem rowsSplit_087_floor :
    rows087.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_087_widths : ∀ c ∈ rows087, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_087_chain

theorem rowsSplit_087_nonempty : rows087 ≠ [] :=
  exactChain_ne_nil rowsSplit_087_chain

theorem rowsSplit_087_first : rows087.head?.map ReceiptCell.lo = some (1813 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_087_last : rows087.getLast?.map ReceiptCell.hi = some (229 / 40 : ℚ) := by
  decide +kernel

theorem rowsSplit_087_length : rows087.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
