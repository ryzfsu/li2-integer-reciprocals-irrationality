/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root120CheckedGcdLiteral

@[expose] public section

namespace Li2Lean.P0.CA.Pinned.Root120CheckedCoprime

/-! Normalized rational literals checked by one coprimality test and one integer
cross-product (Lean engineering of the `Root120CheckedGcd` literal twins: the same
literal values, without the fuel-bounded Euclidean recursion). -/

theorem mk_eq_div (A : Int) (B : Nat) (hB : B ≠ 0) (hc : Nat.Coprime A.natAbs B)
    (n : Int) (d : Nat) (hd : d ≠ 0) (h : n * (B : Int) = A * (d : Int)) :
    Rat.mk' A B hB hc = (n : Rat) / (d : Rat) := by
  have hq : Rat.mk' A B hB hc = (A : Rat) / (B : Rat) :=
    (Rat.num_div_den (Rat.mk' A B hB hc)).symm
  have hB' : (B : Rat) ≠ 0 := by exact_mod_cast hB
  have hd' : (d : Rat) ≠ 0 := by exact_mod_cast hd
  rw [hq, div_eq_div_iff hB' hd']
  exact_mod_cast h.symm

/-- A coprime `Rat.normalize` (the `g = 1` branch, no `divExact`) equals the scaled literal `n / d`. -/
theorem norm_eq_div (A : Int) (B : Nat) (hB : B ≠ 0) (g : Nat) (hg : g ≠ 0) (n : Int) (d : Nat)
    (hn : n = A * (g : Int)) (hd : d = B * g) :
    Rat.normalize A B hB = (n : Rat) / (d : Rat) := by
  rw [Rat.normalize_eq_mkRat, Rat.mkRat_eq_div, hn, hd]
  have hg' : (g : Rat) ≠ 0 := by exact_mod_cast hg
  push_cast
  rw [mul_div_mul_right _ _ hg']

end Li2Lean.P0.CA.Pinned.Root120CheckedCoprime

end
