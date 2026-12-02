/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.LogAtan

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

/-- A positive reduced fraction. -/
structure ReductionWitness where
  num : Nat
  den : Nat

namespace ReductionWitness

/-- The reduced fraction, computed in the kernel by `Nat.gcd` and `Nat.div`. -/
def ofGcd (n d : Nat) : ReductionWitness :=
  ⟨Nat.div n (Nat.gcd n d), Nat.div d (Nat.gcd n d)⟩

def valid (n d : Nat) (w : ReductionWitness) : Bool :=
  Nat.blt 0 n && Nat.blt 0 d && Nat.blt 0 w.num && Nat.blt 0 w.den &&
  Nat.beq (Nat.mul w.num d) (Nat.mul n w.den) &&
  Nat.beq (Nat.gcd w.num w.den) 1

/-- Interpret a raw fraction as a rational after the Boolean computation. -/
def decode (n d : Nat) : ℚ := (n : ℚ) / (d : ℚ)

theorem reduced_of_valid {n d : Nat} {w : ReductionWitness} (h : w.valid n d = true) :
    Nat.Coprime w.num w.den := by
  simp only [valid, Bool.and_eq_true, Nat.beq_eq] at h
  exact h.2

theorem normalized_of_valid {n d : Nat} {w : ReductionWitness} (h : w.valid n d = true) :
    (decode n d).num.natAbs = w.num ∧ (decode n d).den = w.den := by
  have hc := reduced_of_valid h
  simp only [valid, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨_, hd⟩, _⟩, hw⟩, he⟩, _⟩ := h
  have hd0 := Nat.ne_of_gt hd
  have hw0 := Nat.ne_of_gt hw
  let r : ℚ := ⟨(w.num : Int), w.den, hw0, hc⟩
  have he' : (n : Int) * (w.den : Int) = (w.num : Int) * (d : Int) := by
    exact_mod_cast he.symm
  have hr : decode n d = r := by
    unfold decode
    rw [show (n : ℚ) = ((n : Int) : ℚ) by simp, ← Rat.mkRat_eq_div,
      ← Rat.normalize_eq_mkRat hd0]
    rw [show r = Rat.normalize (w.num : Int) w.den hw0 from Rat.mk_eq_normalize _ _ _ _]
    exact (Rat.normalize_eq_iff hd0 hw0).2 he'
  rw [hr]
  exact ⟨rfl, rfl⟩

/-- The exponent is represented by its positive and negative parts. -/
structure Exponent where
  positive : Nat
  negative : Nat

namespace Exponent

def ofDiff (a b : Nat) : Exponent := ⟨Nat.sub a b, Nat.sub b a⟩

def decode (e : Exponent) : Int := (e.positive : Int) - (e.negative : Int)

theorem ofDiff_val (a b : Nat) : (ofDiff a b).decode = (a : Int) - (b : Int) := by
  change (↑(a - b : Nat) : Int) - ↑(b - a : Nat) = (a : Int) - (b : Int)
  omega

def inc (k : Exponent) : Exponent := ofDiff (Nat.succ k.positive) k.negative
def dec (k : Exponent) : Exponent := ofDiff k.positive (Nat.succ k.negative)

theorem ofDiff_one_zero (a b : Nat) : (ofDiff a b).positive = 0 ∨ (ofDiff a b).negative = 0 := by
  change a - b = 0 ∨ b - a = 0
  omega

theorem inc_val (k : Exponent) : k.inc.decode = k.decode + 1 := by
  rw [inc, ofDiff_val, decode, Int.natCast_succ]
  omega

theorem dec_val (k : Exponent) : k.dec.decode = k.decode - 1 := by
  rw [dec, ofDiff_val, decode, Int.natCast_succ]
  omega

end Exponent

def initial (w : ReductionWitness) : Exponent :=
  Exponent.ofDiff (Nat.log2 w.num) (Nat.log2 w.den)

theorem initial_sound {n d : Nat} {w : ReductionWitness} (h : w.valid n d = true) :
    w.initial.decode =
      (Nat.log2 (decode n d).num.natAbs : Int) - (Nat.log2 (decode n d).den : Int) := by
  obtain ⟨hn, hd⟩ := normalized_of_valid h
  rw [hn, hd, initial, Exponent.ofDiff_val]

def scaled (n d : Nat) (k : Exponent) : Nat × Nat :=
  (Nat.shiftLeft n k.negative, Nat.shiftLeft d k.positive)

/-- Test the same two strict mantissa bounds as the original logarithm. -/
def adjust (n d : Nat) (k : Exponent) : Exponent :=
  let m := scaled n d k
  cond (Nat.blt (Nat.mul 4 m.2) (Nat.mul 3 m.1)) k.inc
    (cond (Nat.blt (Nat.mul 3 m.1) (Nat.mul 2 m.2)) k.dec k)

def reduce (n d : Nat) (w : ReductionWitness) : Exponent := adjust n d w.initial

theorem reduce_one_zero (n d : Nat) (w : ReductionWitness) :
    (w.reduce n d).positive = 0 ∨ (w.reduce n d).negative = 0 := by
  unfold reduce adjust
  dsimp only
  cases Nat.blt (Nat.mul 4 (scaled n d w.initial).2) (Nat.mul 3 (scaled n d w.initial).1) <;>
    cases Nat.blt (Nat.mul 3 (scaled n d w.initial).1) (Nat.mul 2 (scaled n d w.initial).2) <;>
    exact Exponent.ofDiff_one_zero _ _

private theorem shiftLeft_mul (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

theorem scaled_den_pos {n d : Nat} (hd : 0 < d) (k : Exponent) : 0 < (scaled n d k).2 := by
  change 0 < Nat.shiftLeft d k.positive
  rw [shiftLeft_mul]
  exact Nat.mul_pos hd (Nat.two_pow_pos k.positive)

theorem scaled_val {n d : Nat} (hd : 0 < d) (k : Exponent)
    (h : k.positive = 0 ∨ k.negative = 0) :
    decode (scaled n d k).1 (scaled n d k).2 = decode n d / pow2z k.decode := by
  rcases k with ⟨p, q⟩
  change p = 0 ∨ q = 0 at h
  simp only [scaled, shiftLeft_mul, decode, Exponent.decode,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rcases h with rfl | rfl
  · cases q with
    | zero => simp [pow2z]
    | succ q =>
      have hq : ¬ (0 : Int) ≤ -(q.succ : Int) := by omega
      have ht : (-(-(q.succ : Int))).toNat = q.succ := by simp
      have hs : pow2z (0 - (q.succ : Int)) = 1 / (2 : ℚ) ^ q.succ := by
        unfold pow2z
        rw [Int.zero_sub, ite_eq_right hq, ht]
      change (n : ℚ) * 2 ^ q.succ / ((d : ℚ) * 2 ^ (0 : Nat)) =
        (n : ℚ) / d / pow2z (0 - (q.succ : Int))
      rw [hs]
      simp only [pow_zero, mul_one, div_div_eq_mul_div, div_one]
      ring
  · simp only [Nat.cast_zero, Int.sub_zero, pow_zero, mul_one, Int.natCast_nonneg,
      ite_eq_left, Int.toNat_natCast, pow2z]
    rw [div_div]

theorem reduce_sound {n d : Nat} {w : ReductionWitness} (h : w.valid n d = true) :
    (w.reduce n d).decode = logRed (decode n d) := by
  have hk := initial_sound h
  simp only [valid, Bool.and_eq_true, Nat.blt_eq] at h
  have hd : 0 < d := h.1.1.1.1.2
  let k := w.initial
  let m := scaled n d k
  have hsign : k.positive = 0 ∨ k.negative = 0 := by
    change Nat.log2 w.num - Nat.log2 w.den = 0 ∨ Nat.log2 w.den - Nat.log2 w.num = 0
    omega
  have hm := scaled_val (n := n) hd k hsign
  have hd' : 0 < m.2 := scaled_den_pos hd k
  have hden : (0 : ℚ) < (m.2 : ℚ) := by exact_mod_cast hd'
  have hhigh : Nat.blt (Nat.mul 4 m.2) (Nat.mul 3 m.1) = true ↔
      (4 / 3 : ℚ) < decode m.1 m.2 := by
    rw [Nat.blt_eq, decode, div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 3) hden]
    change 4 * m.2 < 3 * m.1 ↔ (4 : ℚ) * m.2 < (m.1 : ℚ) * 3
    rw [mul_comm (m.1 : ℚ) 3]
    exact_mod_cast (Iff.rfl : 4 * m.2 < 3 * m.1 ↔ 4 * m.2 < 3 * m.1)
  have hlow : Nat.blt (Nat.mul 3 m.1) (Nat.mul 2 m.2) = true ↔
      decode m.1 m.2 < (2 / 3 : ℚ) := by
    rw [Nat.blt_eq, decode, div_lt_div_iff₀ hden (by norm_num : (0 : ℚ) < 3)]
    change 3 * m.1 < 2 * m.2 ↔ (m.1 : ℚ) * 3 < (2 : ℚ) * m.2
    rw [mul_comm (m.1 : ℚ) 3]
    exact_mod_cast (Iff.rfl : 3 * m.1 < 2 * m.2 ↔ 3 * m.1 < 2 * m.2)
  change decode m.1 m.2 = _ at hm
  rw [hm] at hhigh hlow
  unfold logRed
  dsimp only
  rw [← hk]
  change (cond (Nat.blt (Nat.mul 4 m.2) (Nat.mul 3 m.1)) k.inc
      (cond (Nat.blt (Nat.mul 3 m.1) (Nat.mul 2 m.2)) k.dec k)).decode =
       (if (4 / 3 : ℚ) < decode n d / pow2z k.decode then k.decode + 1
        else if decode n d / pow2z k.decode < (2 / 3 : ℚ) then k.decode - 1
        else k.decode)
  cases hb : Nat.blt (Nat.mul 4 m.2) (Nat.mul 3 m.1)
  · have hb' : ¬ (4 / 3 : ℚ) < decode n d / pow2z k.decode :=
      fun hr => by have e := hhigh.mpr hr; rw [hb] at e; contradiction
    cases hc : Nat.blt (Nat.mul 3 m.1) (Nat.mul 2 m.2)
    · have hc' : ¬ decode n d / pow2z k.decode < (2 / 3 : ℚ) :=
        fun hr => by have e := hlow.mpr hr; rw [hc] at e; contradiction
      simp [hb', hc']
    · simp [hb', hlow.mp hc, Exponent.dec_val]
  · simp [hhigh.mp hb, Exponent.inc_val]

end ReductionWitness

end Li2Lean.P0.CA.Contour.NatCheck
end
