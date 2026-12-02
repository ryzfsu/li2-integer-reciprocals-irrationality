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

theorem rowsSplit_082_chainOK : chainOK rows082 (859 / 160 : ℚ) (1737 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_082_chain : ExactChain rows082 (859 / 160 : ℚ) (1737 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_082_chainOK)

theorem rowsSplit_082_floor :
    rows082.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_082_widths : ∀ c ∈ rows082, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_082_chain

theorem rowsSplit_082_nonempty : rows082 ≠ [] :=
  exactChain_ne_nil rowsSplit_082_chain

theorem rowsSplit_082_first : rows082.head?.map ReceiptCell.lo = some (859 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_082_last : rows082.getLast?.map ReceiptCell.hi = some (1737 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_082_length : rows082.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
