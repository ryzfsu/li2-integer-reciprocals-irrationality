/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.Kit.ReceiptChain
public import Mathlib.Algebra.Order.Ring.Rat

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

abbrev RowI := ℤ × ℕ × ℤ × ℕ × ℚ

def RowI.toCell (r : RowI) : ReceiptCell :=
  ⟨(r.1 : ℚ) / r.2.1, (r.2.2.1 : ℚ) / r.2.2.2.1, r.2.2.2.2⟩

end Li2Lean.P0.CA.Frequency
end
