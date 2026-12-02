/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.ConfigRectangleBase

@[expose] public section

namespace Li2Lean.P0.ConfigRectangleBounds.FixedRows
open Li2Lean.P0.CA.Pinned

/-- Equal-width natural number digits with kernel indexing by a shift and a mask. -/
structure Digits where
  width : ℕ
  payload : ℕ

def Digits.get (digits : Digits) (i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight digits.payload (Nat.mul digits.width i))
    (Nat.sub (Nat.shiftLeft 1 digits.width) 1)

/-- The four entries encode the lower and upper numerators as differences. -/
structure Interval where
  loPos : ℕ
  loNeg : ℕ
  hiPos : ℕ
  hiNeg : ℕ

def Interval.zero : Interval := ⟨0, 0, 0, 0⟩

def Interval.add (a b : Interval) : Interval :=
  ⟨Nat.add a.loPos b.loPos, Nat.add a.loNeg b.loNeg,
    Nat.add a.hiPos b.hiPos, Nat.add a.hiNeg b.hiNeg⟩

def Interval.sub (a b : Interval) : Interval :=
  ⟨Nat.add a.loPos b.hiNeg, Nat.add a.loNeg b.hiPos,
    Nat.add a.hiPos b.loNeg, Nat.add a.hiNeg b.loPos⟩

def Interval.scale (m : ℕ) (a : Interval) : Interval :=
  ⟨Nat.mul m a.loPos, Nat.mul m a.loNeg, Nat.mul m a.hiPos, Nat.mul m a.hiNeg⟩

def Interval.decode (a : Interval) (d : ℚ) : QI :=
  ⟨((a.loPos : ℚ) - a.loNeg) / d, ((a.hiPos : ℚ) - a.hiNeg) / d⟩

structure Table where
  loPos : Digits
  loNeg : Digits
  hiPos : Digits
  hiNeg : Digits

def Table.get (t : Table) (i : ℕ) : Interval :=
  ⟨t.loPos.get i, t.loNeg.get i, t.hiPos.get i, t.hiNeg.get i⟩

universe u

def materialize {α : Type u} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f

theorem get_materialize {α : Type u} (n : ℕ) (f : ℕ → α) (i : ℕ) (fallback : α) (hi : i < n) :
    (materialize n f).getD i fallback = f i := by
  simp [materialize, List.getD_eq_getElem?_getD, hi]

theorem decode_zero (d : ℚ) : Interval.zero.decode d = QI.pt 0 := by
  simp [Interval.zero, Interval.decode, QI.pt]

theorem decode_add (a b : Interval) (d : ℚ) :
    (a.add b).decode d = QI.add (a.decode d) (b.decode d) := by
  unfold Interval.add Interval.decode QI.add
  simp only [Nat.add_eq, Nat.cast_add]
  congr 1 <;> rw [← add_div] <;> ring

theorem decode_sub (a b : Interval) (d : ℚ) :
    (a.sub b).decode d = QI.sub (a.decode d) (b.decode d) := by
  unfold Interval.sub Interval.decode QI.sub QI.add QI.neg
  simp only [Nat.add_eq, Nat.cast_add]
  congr 1 <;> rw [← sub_eq_add_neg, ← sub_div] <;> ring

theorem natMulNotation (a b : ℕ) : Nat.mul a b = a * b := rfl

theorem decode_scale (m : ℕ) (a : Interval) (d weightDen : ℚ) (hw : 0 ≤ weightDen) :
    (Interval.scale m a).decode (weightDen * d) =
      QI.smul ((m : ℚ) / weightDen) (a.decode d) := by
  rw [QI.smul, if_pos (div_nonneg (Nat.cast_nonneg m) hw)]
  simp only [Interval.decode, Interval.scale, natMulNotation, Nat.cast_mul, div_mul_div_comm, mul_sub]

/-- Compare the signed endpoints by cross multiplication. -/
def subset (a b : Interval) (ad bd : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul b.loPos ad) (Nat.mul a.loNeg bd))
    (Nat.add (Nat.mul a.loPos bd) (Nat.mul b.loNeg ad)) &&
  Nat.ble (Nat.add (Nat.mul a.hiPos bd) (Nat.mul b.hiNeg ad))
    (Nat.add (Nat.mul b.hiPos ad) (Nat.mul a.hiNeg bd))

theorem subset_sound (a b : Interval) (ad bd : ℕ) (ha : 0 < ad) (hb : 0 < bd)
    (h : subset a b ad bd = true) : QI.subset (a.decode ad) (b.decode bd) = true := by
  unfold subset at h
  have hchecks := Bool.and_eq_true_iff.mp h
  have hlow := Nat.le_of_ble_eq_true hchecks.1
  have hhigh := Nat.le_of_ble_eq_true hchecks.2
  have hlowQ : ((b.loPos * ad + a.loNeg * bd : ℕ) : ℚ) ≤
      ((a.loPos * bd + b.loNeg * ad : ℕ) : ℚ) := by exact_mod_cast hlow
  have hhighQ : ((a.hiPos * bd + b.hiNeg * ad : ℕ) : ℚ) ≤
      ((b.hiPos * ad + a.hiNeg * bd : ℕ) : ℚ) := by exact_mod_cast hhigh
  push_cast at hlowQ hhighQ
  unfold QI.subset
  apply decide_eq_true
  have haQ : (0 : ℚ) < ad := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < bd := by exact_mod_cast hb
  change (_ / (bd : ℚ) ≤ _ / (ad : ℚ)) ∧ (_ / (ad : ℚ) ≤ _ / (bd : ℚ))
  constructor
  · apply (div_le_div_iff₀ hbQ haQ).2
    simp only [sub_mul]
    linarith only [hlowQ]
  · apply (div_le_div_iff₀ haQ hbQ).2
    simp only [sub_mul]
    linarith only [hhighQ]

def eq (a b : Interval) : Bool :=
  Nat.beq (Nat.add a.loPos b.loNeg) (Nat.add b.loPos a.loNeg) &&
  Nat.beq (Nat.add a.hiPos b.hiNeg) (Nat.add b.hiPos a.hiNeg)

theorem eq_sound (a b : Interval) (d : ℚ) (h : eq a b = true) :
    a.decode d = b.decode d := by
  unfold eq at h
  have hchecks := Bool.and_eq_true_iff.mp h
  have hlow : ((a.loPos + b.loNeg : ℕ) : ℚ) = ((b.loPos + a.loNeg : ℕ) : ℚ) := by
    exact_mod_cast (Nat.beq_eq_true_eq _ _).mp hchecks.1
  have hhigh : ((a.hiPos + b.hiNeg : ℕ) : ℚ) = ((b.hiPos + a.hiNeg : ℕ) : ℚ) := by
    exact_mod_cast (Nat.beq_eq_true_eq _ _).mp hchecks.2
  push_cast at hlow hhigh
  have elo : (a.loPos : ℚ) - a.loNeg = (b.loPos : ℚ) - b.loNeg := by linarith only [hlow]
  have ehi : (a.hiPos : ℚ) - a.hiNeg = (b.hiPos : ℚ) - b.hiNeg := by linarith only [hhigh]
  simp only [Interval.decode, elo, ehi]

/-- Check a power-of-two range with logarithmic recursion depth. -/
def all (check : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec check (fun k run start => run start && run (start + Nat.pow 2 k))

theorem all_sound (check : ℕ → Bool) (k start i : ℕ)
    (h : all check k start = true) (hstart : start ≤ i) (hend : i < start + 2 ^ k) :
    check i = true := by
  induction k generalizing start with
  | zero =>
    have e : i = start := by simp at hend; omega
    subst i
    exact h
  | succ k ih =>
    change (all check k start && all check k (start + 2 ^ k)) = true at h
    rw [Nat.pow_succ] at hend
    have hchecks := Bool.and_eq_true_iff.mp h
    by_cases hi : i < start + 2 ^ k
    · exact ih start hchecks.1 hstart hi
    · exact ih (start + 2 ^ k) hchecks.2 (by omega) (by omega)

def sum (f : ℕ → Interval) (n : ℕ) : Interval :=
  Nat.rec Interval.zero (fun j accum => accum.add (f j)) n

theorem decode_sum (f : ℕ → Interval) (g : ℕ → QI) (d : ℚ) (n : ℕ)
    (h : ∀ j < n, (f j).decode d = g j) : (sum f n).decode d = sumIdx n g := by
  induction n with
  | zero => exact decode_zero d
  | succ n ih =>
    change ((sum f n).add (f n)).decode d = QI.add (sumIdx n g) (g n)
    rw [decode_add, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

end Li2Lean.P0.ConfigRectangleBounds.FixedRows

end
