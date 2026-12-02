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

theorem rowsSplit_090_chainOK : chainOK rows090 (187 / 32 : ℚ) (1889 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_090_chain : ExactChain rows090 (187 / 32 : ℚ) (1889 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_090_chainOK)

theorem rowsSplit_090_floor :
    rows090.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_090_widths : ∀ c ∈ rows090, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_090_chain

theorem rowsSplit_090_nonempty : rows090 ≠ [] :=
  exactChain_ne_nil rowsSplit_090_chain

theorem rowsSplit_090_first : rows090.head?.map ReceiptCell.lo = some (187 / 32 : ℚ) := by
  decide +kernel

theorem rowsSplit_090_last : rows090.getLast?.map ReceiptCell.hi = some (1889 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_090_length : rows090.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
