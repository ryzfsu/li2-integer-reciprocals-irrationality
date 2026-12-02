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

theorem rowsSplit_061_chainOK : chainOK rows061 (1319 / 320 : ℚ) (669 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_061_chain : ExactChain rows061 (1319 / 320 : ℚ) (669 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_061_chainOK)

theorem rowsSplit_061_floor :
    rows061.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_061_widths : ∀ c ∈ rows061, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_061_chain

theorem rowsSplit_061_nonempty : rows061 ≠ [] :=
  exactChain_ne_nil rowsSplit_061_chain

theorem rowsSplit_061_first : rows061.head?.map ReceiptCell.lo = some (1319 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_061_last : rows061.getLast?.map ReceiptCell.hi = some (669 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_061_length : rows061.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
