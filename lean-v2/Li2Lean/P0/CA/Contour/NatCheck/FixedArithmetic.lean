/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.NatCheck.Signed

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

theorem andTrue {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  simp only [Bool.and_eq_true]

/-- A signed interval numerator. Callers specify the common denominator. -/
structure TickInterval where
  lo : Z
  hi : Z

namespace TickInterval

def grid : Nat := 1099511627776
def zero : TickInterval := ⟨Z.nat 0, Z.nat 0⟩

def pt (n : Z) : TickInterval := ⟨n, n⟩

def add (i j : TickInterval) : TickInterval := ⟨i.lo.add j.lo, i.hi.add j.hi⟩

def neg (i : TickInterval) : TickInterval := ⟨i.hi.neg, i.lo.neg⟩

def sub (i j : TickInterval) : TickInterval := add i (neg j)

def extend (i : TickInterval) (n : Nat) : TickInterval :=
  ⟨i.lo.mulNat n, i.hi.mulNat n⟩

def smul (n : Z) (i : TickInterval) : TickInterval :=
  cond ((Z.nat 0).le n) ⟨n.mul i.lo, n.mul i.hi⟩ ⟨n.mul i.hi, n.mul i.lo⟩

def down (n : Z) (d : Nat) : Z := (n.mulNat grid).ediv d

def up (n : Z) (d : Nat) : Z := (down n.neg d).neg

def rnd (i : TickInterval) (d : Nat) : TickInterval :=
  ⟨down i.lo d, up i.hi d⟩

def sumAt (x : TickInterval) (dx : Nat) (y : TickInterval) (dy : Nat) : TickInterval :=
  (x.extend dy).add (y.extend dx)

def decode (i : TickInterval) (d : Nat) : QI :=
  ⟨(i.lo.val : ℚ) / d, (i.hi.val : ℚ) / d⟩

theorem divNat_pos {d : Nat} (hd : 0 < d) : (0 : ℚ) < d := by exact_mod_cast hd

theorem divNat_ne {d : Nat} (hd : d ≠ 0) : (d : ℚ) ≠ 0 := by exact_mod_cast hd

@[simp] theorem cast_natAdd (a b : Nat) : (Nat.add a b : ℚ) = (a : ℚ) + b := Nat.cast_add _ _
@[simp] theorem cast_natMul (a b : Nat) : (Nat.mul a b : ℚ) = (a : ℚ) * b := Nat.cast_mul _ _
@[simp] theorem cast_natPow (a b : Nat) : (Nat.pow a b : ℚ) = (a : ℚ) ^ b := Nat.cast_pow _ _
theorem cast_natSub {a b : Nat} (h : b ≤ a) : (Nat.sub a b : ℚ) = (a : ℚ) - b := Nat.cast_sub h

theorem val_div_mul (x y : Z) (dx dy : Nat) :
    ((x.mul y).val : ℚ) / Nat.mul dx dy = ((x.val : ℚ) / dx) * ((y.val : ℚ) / dy) := by
  change ((x.mul y).val : ℚ) / ↑(dx * dy : Nat) = _
  rw [Z.val_mul, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem val_div_abs (x : Z) (d : Nat) :
    |(x.val : ℚ) / d| = (x.magnitude : ℚ) / d := by
  have hd : |(d : ℚ)| = (d : ℚ) := abs_of_nonneg (Nat.cast_nonneg d)
  rw [abs_div, hd]
  congr 1
  obtain ⟨s, n⟩ := x
  cases s <;> simp [Z.val, Int.negOfNat_eq]

theorem smul_val (k : Z) (i : TickInterval) (dk di : Nat) (h : 0 < dk) :
    (i.smul k).decode (Nat.mul dk di) = QI.smul ((k.val : ℚ) / dk) (i.decode di) := by
  have hsign : (Z.nat 0).le k = true ↔ (0 : ℚ) ≤ (k.val : ℚ) / dk := by
    rw [Z.le_true, Z.val_nat, Int.natCast_zero, le_div_iff₀ (divNat_pos h), zero_mul]
    exact_mod_cast (Iff.rfl : (0 : Int) ≤ k.val ↔ 0 ≤ k.val)
  unfold smul QI.smul
  cases hk : (Z.nat 0).le k
  · have hn : ¬ (0 : ℚ) ≤ (k.val : ℚ) / dk := fun hx => by simpa [hk] using hsign.mpr hx
    simp only [Bool.cond_false, ite_eq_right hn, decode, val_div_mul]
  · simp only [Bool.cond_true, ite_eq_left (hsign.mp hk), decode, val_div_mul]

theorem smul_int_val (k : Z) (i : TickInterval) (d : Nat) :
    (i.smul k).decode d = QI.smul (k.val : ℚ) (i.decode d) := by
  have h := smul_val k i 1 d Nat.one_pos
  change (i.smul k).decode (1 * d) = _ at h
  simpa only [Nat.one_mul, Nat.cast_one, div_one] using h

@[simp] theorem zero_val (d : Nat) : zero.decode d = QI.pt 0 := by
  simp [zero, decode, QI.pt]

@[simp] theorem pt_val (n : Z) (d : Nat) :
    (pt n).decode d = QI.pt ((n.val : ℚ) / d) := rfl

@[simp] theorem add_val (i j : TickInterval) (d : Nat) :
    (add i j).decode d = QI.add (i.decode d) (j.decode d) := by
  simp [add, decode, QI.add, add_div]

@[simp] theorem neg_val (i : TickInterval) (d : Nat) :
    i.neg.decode d = QI.neg (i.decode d) := by
  simp [neg, decode, QI.neg, neg_div]

@[simp] theorem sub_val (i j : TickInterval) (d : Nat) :
    (sub i j).decode d = QI.sub (i.decode d) (j.decode d) := by
  rw [sub, add_val, neg_val]
  simp [QI.add, QI.neg, QI.sub, sub_eq_add_neg]

theorem extend_val (i : TickInterval) (d n : Nat) (hn : n ≠ 0) :
    (i.extend n).decode (Nat.mul d n) = i.decode d := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp [extend, decode, Nat.cast_mul, mul_div_mul_right _ _ hn']

theorem sumAt_val (i j : TickInterval) (di dj : Nat) (hi : di ≠ 0) (hj : dj ≠ 0) :
    (sumAt i di j dj).decode (Nat.mul di dj) = QI.add (i.decode di) (j.decode dj) := by
  rw [sumAt, add_val, extend_val _ _ _ hj,
    show Nat.mul di dj = Nat.mul dj di from Nat.mul_comm di dj, extend_val _ _ _ hi]

private theorem cancel_positive_scale (n d g : Int) (hd : 0 < d) (hg : 0 < g) :
    (n * g) / (d * g) = n / d := by
  have hbd : 0 < d * g := Int.mul_pos hd hg
  apply (Int.ediv_eq_iff_of_pos hbd).2
  have hq := (Int.ediv_eq_iff_of_pos hd).1 (rfl : n / d = n / d)
  constructor
  · rw [← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right hq.1 (Int.le_of_lt hg)
  · rw [← Int.mul_assoc, ← Int.add_mul]
    exact Int.mul_lt_mul_of_pos_right hq.2 hg

theorem down_val (n : Z) {d : Nat} (hd : d ≠ 0) :
    ((down n d).val : ℚ) / grid = QI.rdn ((n.val : ℚ) / d) := by
  let q := Rat.normalize n.val d hd
  have hq : q = (n.val : ℚ) / d := by
    change Rat.normalize n.val d hd = _
    rw [Rat.normalize_eq_mkRat, Rat.mkRat_eq_div]
  obtain ⟨g, hg, hn, hd'⟩ := Rat.normalize_num_den' n.val d hd
  change n.val = q.num * (g : Int) at hn
  change d = q.den * g at hd'
  have hg' : (0 : Int) < g := by exact_mod_cast Nat.pos_of_ne_zero hg
  have hgI : (grid : Int) = 2 ^ QI.prec := rfl
  have hgQ : (grid : ℚ) = 2 ^ QI.prec := by exact_mod_cast hgI
  rw [← hq]
  simp only [down, Z.val_ediv _ (Nat.pos_of_ne_zero hd), Z.val_mulNat, QI.rdn, ← hgI, ← hgQ]
  have hqd : (0 : Int) < q.den := by exact_mod_cast q.den_pos
  have hfloor : n.val * (grid : Int) / (d : Int) = q.num * (grid : Int) / (q.den : Int) := by
    conv_lhs => rw [hn, hd', Nat.cast_mul, Int.mul_right_comm, cancel_positive_scale _ _ _ hqd hg']
  rw [hfloor]

theorem up_val (n : Z) {d : Nat} (hd : d ≠ 0) :
    ((up n d).val : ℚ) / grid = QI.rup ((n.val : ℚ) / d) := by
  rw [up, Z.val_neg, Int.cast_neg, neg_div, down_val _ hd, Z.val_neg, Int.cast_neg, neg_div, QI.rup]

theorem rnd_val (i : TickInterval) (d : Nat) (hd : d ≠ 0) :
    (i.rnd d).decode grid = QI.rnd (i.decode d) := by
  simp [rnd, decode, QI.rnd, down_val _ hd, up_val _ hd]

end TickInterval

end Li2Lean.P0.CA.Contour.NatCheck
end
