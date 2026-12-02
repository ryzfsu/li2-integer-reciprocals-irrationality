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

theorem rowsSplit_102_chainOK : chainOK rows102 (1049 / 160 : ℚ) (2117 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_102_chain : ExactChain rows102 (1049 / 160 : ℚ) (2117 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_102_chainOK)

theorem rowsSplit_102_floor :
    rows102.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_102_widths : ∀ c ∈ rows102, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_102_chain

theorem rowsSplit_102_nonempty : rows102 ≠ [] :=
  exactChain_ne_nil rowsSplit_102_chain

theorem rowsSplit_102_first : rows102.head?.map ReceiptCell.lo = some (1049 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_102_last : rows102.getLast?.map ReceiptCell.hi = some (2117 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_102_length : rows102.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
