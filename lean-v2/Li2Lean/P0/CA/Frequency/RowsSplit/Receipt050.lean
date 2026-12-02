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

theorem rowsSplit_050_chainOK : chainOK rows050 (111 / 32 : ℚ) (1129 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_050_chain : ExactChain rows050 (111 / 32 : ℚ) (1129 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_050_chainOK)

theorem rowsSplit_050_floor :
    rows050.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_050_widths : ∀ c ∈ rows050, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_050_chain

theorem rowsSplit_050_nonempty : rows050 ≠ [] :=
  exactChain_ne_nil rowsSplit_050_chain

theorem rowsSplit_050_first : rows050.head?.map ReceiptCell.lo = some (111 / 32 : ℚ) := by
  decide +kernel

theorem rowsSplit_050_last : rows050.getLast?.map ReceiptCell.hi = some (1129 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_050_length : rows050.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
