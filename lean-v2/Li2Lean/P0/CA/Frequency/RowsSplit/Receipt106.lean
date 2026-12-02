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

theorem rowsSplit_106_chainOK : chainOK rows106 (1087 / 160 : ℚ) (2193 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_106_chain : ExactChain rows106 (1087 / 160 : ℚ) (2193 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_106_chainOK)

theorem rowsSplit_106_floor :
    rows106.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_106_widths : ∀ c ∈ rows106, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_106_chain

theorem rowsSplit_106_nonempty : rows106 ≠ [] :=
  exactChain_ne_nil rowsSplit_106_chain

theorem rowsSplit_106_first : rows106.head?.map ReceiptCell.lo = some (1087 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_106_last : rows106.getLast?.map ReceiptCell.hi = some (2193 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_106_length : rows106.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
