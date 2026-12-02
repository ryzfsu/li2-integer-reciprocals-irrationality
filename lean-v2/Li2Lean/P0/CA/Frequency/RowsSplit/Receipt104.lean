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

theorem rowsSplit_104_chainOK : chainOK rows104 (267 / 40 : ℚ) (431 / 64 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_104_chain : ExactChain rows104 (267 / 40 : ℚ) (431 / 64 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_104_chainOK)

theorem rowsSplit_104_floor :
    rows104.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_104_widths : ∀ c ∈ rows104, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_104_chain

theorem rowsSplit_104_nonempty : rows104 ≠ [] :=
  exactChain_ne_nil rowsSplit_104_chain

theorem rowsSplit_104_first : rows104.head?.map ReceiptCell.lo = some (267 / 40 : ℚ) := by
  decide +kernel

theorem rowsSplit_104_last : rows104.getLast?.map ReceiptCell.hi = some (431 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_104_length : rows104.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
