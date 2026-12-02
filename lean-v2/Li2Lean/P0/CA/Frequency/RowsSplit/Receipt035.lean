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

theorem rowsSplit_035_chainOK : chainOK rows035 (165 / 64 : ℚ) (211 / 80 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_035_chain : ExactChain rows035 (165 / 64 : ℚ) (211 / 80 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_035_chainOK)

theorem rowsSplit_035_floor :
    rows035.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_035_widths : ∀ c ∈ rows035, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_035_chain

theorem rowsSplit_035_nonempty : rows035 ≠ [] :=
  exactChain_ne_nil rowsSplit_035_chain

theorem rowsSplit_035_first : rows035.head?.map ReceiptCell.lo = some (165 / 64 : ℚ) := by
  decide +kernel

theorem rowsSplit_035_last : rows035.getLast?.map ReceiptCell.hi = some (211 / 80 : ℚ) := by
  decide +kernel

theorem rowsSplit_035_length : rows035.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
