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

theorem rowsSplit_021_chainOK : chainOK rows021 (559 / 320 : ℚ) (289 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_021_chain : ExactChain rows021 (559 / 320 : ℚ) (289 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_021_chainOK)

theorem rowsSplit_021_floor :
    rows021.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_021_widths : ∀ c ∈ rows021, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_021_chain

theorem rowsSplit_021_nonempty : rows021 ≠ [] :=
  exactChain_ne_nil rowsSplit_021_chain

theorem rowsSplit_021_first : rows021.head?.map ReceiptCell.lo = some (559 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_021_last : rows021.getLast?.map ReceiptCell.hi = some (289 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_021_length : rows021.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
