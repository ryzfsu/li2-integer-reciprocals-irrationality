/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.Arith

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

/-- A Boolean sign and a natural magnitude. -/
structure Z where
  negative : Bool
  magnitude : Nat

namespace Z

def nat (m : Nat) : Z := ⟨false, m⟩
def negNat (m : Nat) : Z := ⟨true, m⟩

def val (x : Z) : Int :=
  cond x.negative (Int.negOfNat x.magnitude) (Int.ofNat x.magnitude)

def neg (x : Z) : Z := ⟨!x.negative, x.magnitude⟩

def diff (a b : Nat) : Z :=
  cond (Nat.ble b a) (nat (Nat.sub a b)) (negNat (Nat.sub b a))

def add (x y : Z) : Z :=
  match x.negative, y.negative with
  | false, false => nat (Nat.add x.magnitude y.magnitude)
  | true, true => negNat (Nat.add x.magnitude y.magnitude)
  | false, true => diff x.magnitude y.magnitude
  | true, false => diff y.magnitude x.magnitude

def sub (x y : Z) : Z := add x (neg y)

def productNegative (a b : Bool) : Bool := cond a (!b) b

def mul (x y : Z) : Z :=
  ⟨productNegative x.negative y.negative, Nat.mul x.magnitude y.magnitude⟩

def mulNat (x : Z) (n : Nat) : Z := ⟨x.negative, Nat.mul x.magnitude n⟩

def le (x y : Z) : Bool :=
  match x.negative, y.negative with
  | false, false => Nat.ble x.magnitude y.magnitude
  | true, true => Nat.ble y.magnitude x.magnitude
  | true, false => true
  | false, true => Nat.beq x.magnitude 0 && Nat.beq y.magnitude 0

/-- Euclidean division by a positive denominator. -/
def ediv (x : Z) (d : Nat) : Z :=
  cond x.negative
    (negNat (Nat.div (Nat.add x.magnitude (Nat.sub d 1)) d))
    (nat (Nat.div x.magnitude d))

def powTwo (k : Z) : Nat × Nat :=
  let pow := Nat.shiftLeft 1 k.magnitude
  cond k.negative (1, pow) (pow, 1)

@[simp] theorem val_nat (m : Nat) : (nat m).val = (m : Int) := rfl
@[simp] theorem val_negNat (m : Nat) : (negNat m).val = -(m : Int) := by
  cases m <;> rfl

@[simp] theorem val_neg (x : Z) : x.neg.val = -x.val := by
  obtain ⟨sign, m⟩ := x
  cases sign <;> simp [val, neg, Int.negOfNat_eq]

@[simp] theorem val_diff (a b : Nat) : (diff a b).val = (a : Int) - (b : Int) := by
  unfold diff
  cases h : Nat.ble b a
  · have ha : a ≤ b := by
      apply Nat.le_of_lt
      apply Nat.lt_of_not_ge
      intro hb
      have htrue := Nat.ble_eq_true_of_le hb
      rw [h] at htrue
      contradiction
    simp only [Bool.cond_false, val_negNat]
    change -(↑(b - a : Nat) : Int) = _
    rw [Int.ofNat_sub ha]
    omega
  · have hb := Nat.le_of_ble_eq_true h
    simp only [Bool.cond_true, val_nat]
    exact Int.ofNat_sub hb

@[simp] theorem val_add (x y : Z) : (x.add y).val = x.val + y.val := by
  obtain ⟨sx, a⟩ := x
  obtain ⟨sy, b⟩ := y
  cases sx <;> cases sy
  · change (↑(a + b : Nat) : Int) = (a : Int) + (b : Int)
    omega
  · change (diff a b).val = _
    rw [val_diff]
    simp [val, Int.negOfNat_eq, sub_eq_add_neg]
  · change (diff b a).val = _
    rw [val_diff]
    simp [val, Int.negOfNat_eq]
    omega
  · change (negNat (a + b)).val = Int.negOfNat a + Int.negOfNat b
    rw [val_negNat, Int.negOfNat_eq, Int.negOfNat_eq]
    change -(↑(a + b : Nat) : Int) = -(a : Int) + -(b : Int)
    omega

@[simp] theorem val_sub (x y : Z) : (x.sub y).val = x.val - y.val := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem val_mul (x y : Z) : (x.mul y).val = x.val * y.val := by
  obtain ⟨sx, a⟩ := x
  obtain ⟨sy, b⟩ := y
  cases sx <;> cases sy <;> simp [mul, productNegative, val, Int.negOfNat_eq, Nat.cast_mul]

@[simp] theorem val_mulNat (x : Z) (n : Nat) : (x.mulNat n).val = x.val * (n : Int) := by
  obtain ⟨s, m⟩ := x
  cases s <;> simp [mulNat, val, Int.negOfNat_eq, Nat.cast_mul]

@[simp] theorem val_abs (x : Z) : x.val.natAbs = x.magnitude := by
  obtain ⟨s, m⟩ := x
  cases s <;> simp [val, Int.negOfNat_eq]

@[simp] theorem le_true (x y : Z) : x.le y = true ↔ x.val ≤ y.val := by
  obtain ⟨sx, a⟩ := x
  obtain ⟨sy, b⟩ := y
  cases sx <;> cases sy
  · change Nat.ble a b = true ↔ (a : Int) ≤ (b : Int)
    rw [Nat.ble_eq]
    omega
  · change (Nat.beq a 0 && Nat.beq b 0) = true ↔ (a : Int) ≤ Int.negOfNat b
    simp only [Bool.and_eq_true, Nat.beq_eq, Int.negOfNat_eq]
    change a = 0 ∧ b = 0 ↔ (a : Int) ≤ -(b : Int)
    omega
  · change true = true ↔ Int.negOfNat a ≤ (b : Int)
    rw [Int.negOfNat_eq]
    change true = true ↔ -(a : Int) ≤ (b : Int)
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · change Nat.ble b a = true ↔ Int.negOfNat a ≤ Int.negOfNat b
    rw [Nat.ble_eq, Int.negOfNat_eq, Int.negOfNat_eq]
    change b ≤ a ↔ -(a : Int) ≤ -(b : Int)
    omega

theorem div_ceil_neg (m d : Nat) (hd : 0 < d) :
    -(↑((m + (d - 1)) / d : Nat) : Int) = (-(m : Int)) / (d : Int) := by
  let q := (m + (d - 1)) / d
  have hq : q * d ≤ m + (d - 1) := Nat.div_mul_le_self _ _
  have hv : m + (d - 1) < (q + 1) * d := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self q)
  have hb : (0 : Int) < (d : Int) := by exact_mod_cast hd
  have h1 : (q : Int) * d ≤ (m + (d - 1) : Nat) := by exact_mod_cast hq
  have h2 : ((m + (d - 1) : Nat) : Int) < (q + 1 : Int) * d := by exact_mod_cast hv
  have hcast : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by
    rw [Int.ofNat_sub (by omega)]
    rfl
  rw [Nat.cast_add, hcast] at h1 h2
  change -(q : Int) = _
  symm
  apply (Int.ediv_eq_iff_of_pos hb).2
  rw [Int.neg_mul]
  rw [Int.add_mul, Int.one_mul] at h2
  omega

@[simp] theorem val_ediv (x : Z) {d : Nat} (hd : 0 < d) :
    (x.ediv d).val = x.val / (d : Int) := by
  obtain ⟨s, m⟩ := x
  cases s
  · change ((Nat.div m d : Nat) : Int) = (m : Int) / (d : Int)
    exact Int.natCast_ediv _ _
  · change (negNat (Nat.div (Nat.add m (Nat.sub d 1)) d)).val = Int.negOfNat m / (d : Int)
    rw [val_negNat, Int.negOfNat_eq]
    exact div_ceil_neg m d hd

end Z
end Li2Lean.P0.CA.Contour.NatCheck
end
