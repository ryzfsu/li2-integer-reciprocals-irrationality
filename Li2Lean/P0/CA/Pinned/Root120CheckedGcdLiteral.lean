/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Mathlib

@[expose] public section

namespace Li2Lean.P0.CA.Pinned.Root120CheckedGcd

/-! Exact project-owned Euclidean proof twin with a checked fuel bound.
No fallback to the original well-founded divisibility proof is present. -/

def gcdDone : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | _ + 1, 0, _ => true
  | fuel + 1, m + 1, n => gcdDone fuel (n % (m + 1)) (m + 1)

def gcdDvd : (fuel m n : Nat) → gcdDone fuel m n = true →
    Nat.gcd m n ∣ m ∧ Nat.gcd m n ∣ n
  | 0, _, _, h => by simp [gcdDone] at h
  | _ + 1, 0, n, _ => by
      simpa only [Nat.gcd_zero_left] using
        (show n ∣ 0 ∧ n ∣ n from ⟨Nat.dvd_zero n, Nat.dvd_refl n⟩)
  | fuel + 1, m + 1, n, h => by
      have ih := gcdDvd fuel (n % (m + 1)) (m + 1) h
      rw [← Nat.gcd_rec] at ih
      exact ⟨ih.2, (Nat.dvd_mod_iff ih.2).1 ih.1⟩

theorem gcdDvd_eq (fuel m n : Nat) (h : gcdDone fuel m n = true) :
    gcdDvd fuel m n h = Nat.gcd_dvd m n := by
  rfl

/-- A rational normalization twin. The fuel certificate proves that the
structural divisibility proof terminates before its impossible zero case.
Plain division removes proof arguments from the numeric fields. -/
def normalize (fuel : Nat) (n : Int) (d : Nat) (hd : d ≠ 0)
    (hf : gcdDone fuel n.natAbs d = true) : Rat :=
  let g := Nat.gcd n.natAbs d
  let hdiv := gcdDvd fuel n.natAbs d hf
  let hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd)
  let hq : 0 < d / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdiv.2) hg
  { num := n / (g : Int)
    den := d / g
    den_nz := Nat.ne_of_gt hq
    reduced := by
      have hn : (g : Int) ∣ n := by
        rw [← Int.dvd_natAbs, Int.ofNat_dvd]
        exact hdiv.1
      rw [Int.natAbs_ediv_of_dvd hn, Int.natAbs_natCast]
      exact Nat.coprime_div_gcd_div_gcd hg }

theorem normalize_eq (fuel : Nat) (n : Int) (d : Nat) (hd : d ≠ 0)
    (hf : gcdDone fuel n.natAbs d = true) :
    normalize fuel n d hd hf = Rat.normalize n d hd := by
  apply Rat.ext
  · simp only [normalize, Rat.normalize_eq]
  · simp only [normalize, Rat.normalize_eq]

theorem normalize_eq_mkRat (fuel : Nat) (n : Int) (d : Nat) (hd : d ≠ 0)
    (hf : gcdDone fuel n.natAbs d = true) :
    normalize fuel n d hd hf = mkRat n d := by
  rw [normalize_eq]
  simp only [mkRat, dif_neg hd]

theorem normalize_eq_div (fuel : Nat) (n : Int) (d : Nat) (hd : d ≠ 0)
    (hf : gcdDone fuel n.natAbs d = true) :
    normalize fuel n d hd hf = (n : Rat) / (d : Rat) :=
  (normalize_eq_mkRat fuel n d hd hf).trans (Rat.mkRat_eq_div n d)

end Li2Lean.P0.CA.Pinned.Root120CheckedGcd

end
