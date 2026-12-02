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

theorem rowsSplit_103_chainOK : chainOK rows103 (2117 / 320 : ℚ) (267 / 40 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_103_chain : ExactChain rows103 (2117 / 320 : ℚ) (267 / 40 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_103_chainOK)

theorem rowsSplit_103_floor :
    rows103.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_103_widths : ∀ c ∈ rows103, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_103_chain

theorem rowsSplit_103_nonempty : rows103 ≠ [] :=
  exactChain_ne_nil rowsSplit_103_chain

theorem rowsSplit_103_first : rows103.head?.map ReceiptCell.lo = some (2117 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_103_last : rows103.getLast?.map ReceiptCell.hi = some (267 / 40 : ℚ) := by
  decide +kernel

theorem rowsSplit_103_length : rows103.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
