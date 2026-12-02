/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.FrozenData.Group04
public import Li2Lean.P0.CA.Frequency.RowsSplit.Core

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

open Data

theorem rowsSplit_077_chainOK : chainOK rows077 (1623 / 320 : ℚ) (821 / 160 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_077_chain : ExactChain rows077 (1623 / 320 : ℚ) (821 / 160 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_077_chainOK)

theorem rowsSplit_077_floor :
    rows077.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_077_widths : ∀ c ∈ rows077, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_077_chain

theorem rowsSplit_077_nonempty : rows077 ≠ [] :=
  exactChain_ne_nil rowsSplit_077_chain

theorem rowsSplit_077_first : rows077.head?.map ReceiptCell.lo = some (1623 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_077_last : rows077.getLast?.map ReceiptCell.hi = some (821 / 160 : ℚ) := by
  decide +kernel

theorem rowsSplit_077_length : rows077.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
