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

theorem rowsSplit_049_chainOK : chainOK rows049 (1091 / 320 : ℚ) (111 / 32 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_049_chain : ExactChain rows049 (1091 / 320 : ℚ) (111 / 32 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_049_chainOK)

theorem rowsSplit_049_floor :
    rows049.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_049_widths : ∀ c ∈ rows049, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_049_chain

theorem rowsSplit_049_nonempty : rows049 ≠ [] :=
  exactChain_ne_nil rowsSplit_049_chain

theorem rowsSplit_049_first : rows049.head?.map ReceiptCell.lo = some (1091 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_049_last : rows049.getLast?.map ReceiptCell.hi = some (111 / 32 : ℚ) := by
  decide +kernel

theorem rowsSplit_049_length : rows049.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
