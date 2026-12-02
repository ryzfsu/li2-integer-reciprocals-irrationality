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

theorem rowsSplit_110_chainOK : chainOK rows110 (225 / 32 : ℚ) (2269 / 320 : ℚ) = true := by
  decide +kernel

theorem rowsSplit_110_chain : ExactChain rows110 (225 / 32 : ℚ) (2269 / 320 : ℚ) :=
  exactChain_iff_spec.mpr (chainOK_spec _ _ _ rowsSplit_110_chainOK)

theorem rowsSplit_110_floor :
    rows110.all (fun c => decide ((-(1673 : ℚ) / 500) + 1 / 10000 ≤ c.lower)) = true := by
  decide +kernel

/-- The chain proof includes the width of every original row. -/
theorem rowsSplit_110_widths : ∀ c ∈ rows110, c.lo ≤ c.hi :=
  rowsSplit_chain_widths rowsSplit_110_chain

theorem rowsSplit_110_nonempty : rows110 ≠ [] :=
  exactChain_ne_nil rowsSplit_110_chain

theorem rowsSplit_110_first : rows110.head?.map ReceiptCell.lo = some (225 / 32 : ℚ) := by
  decide +kernel

theorem rowsSplit_110_last : rows110.getLast?.map ReceiptCell.hi = some (2269 / 320 : ℚ) := by
  decide +kernel

theorem rowsSplit_110_length : rows110.length = 128 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency
end
