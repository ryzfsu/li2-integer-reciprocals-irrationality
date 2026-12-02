/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group02
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_047_chainOK : chainOK rows047 (1053 / 320 : ℚ) (67 / 20 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_047_chain : ExactChain rows047 (1053 / 320 : ℚ) (67 / 20 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_047_chainOK)

theorem rowsSplit_047_floor :
    rows047.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_047_widths : ∀ c ∈ rows047, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_047_chain

theorem rowsSplit_047_nonempty : rows047 ≠ [] :=
  exactChain_ne_nil rowsSplit_047_chain

theorem rowsSplit_047_first : rows047.head?.map ReceiptCell.lo = some (1053 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_047_last : rows047.getLast?.map ReceiptCell.hi = some (67 / 20 : ℚ) := by
  decide +kernel

theorem rowsSplit_047_length : rows047.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
