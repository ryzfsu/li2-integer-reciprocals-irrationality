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

theorem rowsSplit_085_chainOK : chainOK rows085 (355 / 64 : ℚ) (897 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_085_chain : ExactChain rows085 (355 / 64 : ℚ) (897 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_085_chainOK)

theorem rowsSplit_085_floor :
    rows085.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_085_widths : ∀ c ∈ rows085, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_085_chain

theorem rowsSplit_085_nonempty : rows085 ≠ [] :=
  exactChain_ne_nil rowsSplit_085_chain

theorem rowsSplit_085_first : rows085.head?.map ReceiptCell.lo = some (355 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_085_last : rows085.getLast?.map ReceiptCell.hi = some (897 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_085_length : rows085.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
