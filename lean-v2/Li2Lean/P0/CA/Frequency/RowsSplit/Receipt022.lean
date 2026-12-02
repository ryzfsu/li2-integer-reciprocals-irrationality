/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group01
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_022_chainOK : chainOK rows022 (289 / 160 : ℚ) (597 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_022_chain : ExactChain rows022 (289 / 160 : ℚ) (597 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_022_chainOK)

theorem rowsSplit_022_floor :
    rows022.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_022_widths : ∀ c ∈ rows022, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_022_chain

theorem rowsSplit_022_nonempty : rows022 ≠ [] :=
  exactChain_ne_nil rowsSplit_022_chain

theorem rowsSplit_022_first : rows022.head?.map ReceiptCell.lo = some (289 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_022_last : rows022.getLast?.map ReceiptCell.hi = some (597 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_022_length : rows022.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
