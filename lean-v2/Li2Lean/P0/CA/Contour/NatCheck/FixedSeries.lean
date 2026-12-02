/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.NatCheck.FixedArithmetic
public import Li2Lean.P0.CA.Contour.NatCheck.LogReduction

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

open TickInterval

def x5Poly (z : Z) (b : Nat) : Z :=
  let b2 := Nat.mul b b
  let b3 := Nat.mul b2 b
  let b4 := Nat.mul b3 b
  let b5 := Nat.mul b4 b
  let h4 := Z.add (Z.nat (Nat.mul 385 b)) (z.mulNat 315)
  let h3 := Z.add (Z.nat (Nat.mul 495 b2)) (z.mul h4)
  let h2 := Z.add (Z.nat (Nat.mul 693 b3)) (z.mul h3)
  let h1 := Z.add (Z.nat (Nat.mul 1155 b4)) (z.mul h2)
  (Z.nat (Nat.mul 3465 b5)).add (z.mul h1)

/-- Numerator of the six-term series over `3465 * d^11`. -/
def poly (alternating : Bool) (n : Z) (d : Nat) : Z :=
  let z := n.mul n
  n.mul (x5Poly (cond alternating z.neg z) (Nat.mul d d))

def polyDen (d : Nat) : Nat := Nat.mul 3465 (Nat.pow d 11)

theorem poly_val (alternating : Bool) (n : Z) (d : Nat) (hd : d ≠ 0) :
    ((poly alternating n d).val : ℚ) / polyDen d =
      let x := (n.val : ℚ) / d
      x * hsum (if alternating then -(x ^ 2) else x ^ 2) 0 6 := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  cases alternating <;>
    simp [poly, polyDen, x5Poly, hsum, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, pow_two] <;>
    (field_simp [hdq] <;> ring)

def constantDen : Nat := 1000000000000000000000

def logTwoTicks : TickInterval :=
  ⟨Z.nat 693147180559945309417, Z.nat 693147180559945309418⟩

theorem logTwoTicks_val : logTwoTicks.decode constantDen = L2 := by
  norm_num [logTwoTicks, constantDen, TickInterval.decode, L2]

def logFinish (l u : Nat) (kd : Z) : TickInterval :=
  let y := Z.diff l grid
  let z := Nat.add l grid
  let p := (poly false y z).mulNat 2
  let pd := polyDen z
  let rem := Z.nat (Nat.mul 2 (Nat.pow y.magnitude 13))
  let rd := Nat.mul (Nat.pow z 11) (Nat.sub (Nat.mul z z) (Nat.mul y.magnitude y.magnitude))
  let interval := sumAt (pt p) pd ⟨rem.neg, rem⟩ rd
  let id := Nat.mul pd rd
  let adjusted := sumAt interval id ⟨Z.nat 0, Z.diff u l⟩ l
  let total := sumAt adjusted (Nat.mul id l) (smul kd logTwoTicks) constantDen
  total.rnd (Nat.mul (Nat.mul id l) constantDen)

/-- One outward-rounded logarithm interval after a verified exponent reduction. -/
def logAt (n d : Nat) (k : ReductionWitness.Exponent) : TickInterval :=
  let coords := ReductionWitness.scaled n d k
  let l := Nat.div (Nat.mul coords.1 grid) coords.2
  let u := Nat.div (Nat.add (Nat.mul coords.1 grid) (Nat.sub coords.2 1)) coords.2
  logFinish l u (Z.diff k.positive k.negative)

def logAtOK (n d : Nat) (w : ReductionWitness) : Bool :=
  let m := ReductionWitness.scaled n d (w.reduce n d)
  Nat.blt 0 (Nat.div (Nat.mul m.1 grid) m.2)

def logWitnessOK (n d : Nat) (w : ReductionWitness) : Bool :=
  Nat.blt 0 d && cond (Nat.beq n 0) true (w.valid n d && logAtOK n d w)

def logTicks (n d : Nat) (w : ReductionWitness) : TickInterval :=
  cond (Nat.beq n 0) zero (logAt n d (w.reduce n d))

private theorem grid_pos : 0 < grid := by decide

private theorem dec_down (n d : Nat) (hd : 0 < d) :
    ((Nat.div (Nat.mul n grid) d : Nat) : ℚ) / grid =
      QI.rdn (ReductionWitness.decode n d) := by
  simpa [down, Z.mulNat, Z.nat, Z.ediv, Z.val, ReductionWitness.decode] using
    down_val (Z.nat n) (Nat.ne_of_gt hd)

private theorem dec_up (n d : Nat) (hd : 0 < d) :
    ((Nat.div (Nat.add (Nat.mul n grid) (Nat.sub d 1)) d : Nat) : ℚ) / grid =
      QI.rup (ReductionWitness.decode n d) := by
  simpa [up, down, Z.mulNat, Z.nat, Z.negNat, Z.ediv, Z.val, Z.neg, Int.negOfNat_eq,
    ReductionWitness.decode] using up_val (Z.nat n) (Nat.ne_of_gt hd)

private theorem log_coordinate (l : Nat) :
    ((Z.diff l grid).val : ℚ) / Nat.add l grid =
      Li2Lean.P0.ConfigLogTaylor.logCoordinate ((l : ℚ) / grid) := by
  have hg := divNat_ne (Nat.ne_of_gt grid_pos)
  have hz : (l : ℚ) + grid ≠ 0 := by positivity
  simp only [Z.val_diff, Int.cast_sub, Int.cast_natCast, Nat.cast_add,
    Li2Lean.P0.ConfigLogTaylor.logCoordinate]
  rw [cast_natAdd]
  field_simp

private theorem grid_gap (l : Nat) (hl : 0 < l) :
    (Z.diff l grid).magnitude ^ 2 < (l + grid) ^ 2 := by
  cases he : Nat.ble grid l
  · simp only [Z.diff, he, cond_false, Z.negNat]
    have : grid - l < l + grid := by omega
    exact Nat.pow_lt_pow_left this (by decide)
  · simp only [Z.diff, he, cond_true, Z.nat]
    have hg := grid_pos
    have : l - grid < l + grid := by omega
    exact Nat.pow_lt_pow_left this (by decide)

private theorem remainder_fraction (a b : Nat) (x : ℚ) (hb : b ≠ 0)
    (hgap : Nat.mul a a < Nat.mul b b) (hx : |x| = (a : ℚ) / b)
    (hsq : x ^ 2 = ((a : ℚ) / b) ^ 2) :
    (Nat.mul 2 (Nat.pow a 13) : ℚ) /
      Nat.mul (Nat.pow b 11) (Nat.sub (Nat.mul b b) (Nat.mul a a)) =
      2 * (|x| ^ 13 / (1 - x ^ 2)) := by
  have hbq := divNat_ne hb
  have hgap' : (a : ℚ) * a < (b : ℚ) * b := by
    change a * a < b * b at hgap
    exact_mod_cast hgap
  have he := sub_ne_zero.mpr hgap'.ne'
  rw [cast_natMul, cast_natPow, cast_natMul, cast_natPow, cast_natSub (Nat.le_of_lt hgap),
    cast_natMul, cast_natMul, hx, hsq, div_pow, div_pow, pow_two (b : ℚ), pow_two (a : ℚ)]
  field_simp [hbq, he] <;> ring

private theorem log_remainder (l : Nat) (hl : 0 < l) :
    let y := Z.diff l grid
    let z := Nat.add l grid
    ((Nat.mul 2 (Nat.pow y.magnitude 13) : Nat) : ℚ) /
        Nat.mul (Nat.pow z 11) (Nat.sub (Nat.mul z z) (Nat.mul y.magnitude y.magnitude)) =
      lremF ((l : ℚ) / grid) nLog := by
  let y := Z.diff l grid
  let z := Nat.add l grid
  have hz : z ≠ 0 := by have := grid_pos; dsimp [z]; omega
  have hgap : Nat.mul y.magnitude y.magnitude < Nat.mul z z := by
    change (Z.diff l grid).magnitude * (Z.diff l grid).magnitude < (l + grid) * (l + grid)
    simpa only [pow_two] using grid_gap l hl
  let x := ((y.val : ℚ) / z)
  have hcoord : x = Li2Lean.P0.ConfigLogTaylor.logCoordinate ((l : ℚ) / grid) := log_coordinate l
  have habs : |x| = (y.magnitude : ℚ) / z := val_div_abs y z
  have hsq : x ^ 2 = ((y.magnitude : ℚ) / z) ^ 2 := by rw [← habs, sq_abs]
  have he := remainder_fraction y.magnitude z x hz hgap habs hsq
  rw [lremF_eq]
  change _ = 2 * (|Li2Lean.P0.ConfigLogTaylor.logCoordinate ((l : ℚ) / grid)| ^ 13 /
    (1 - Li2Lean.P0.ConfigLogTaylor.logCoordinate ((l : ℚ) / grid) ^ 2))
  rw [← hcoord]
  exact he

private theorem logFinish_val (l u : Nat) (k : Z) (hl : 0 < l) (q : ℚ)
    (hL : (l : ℚ) / grid = QI.rdn q) (hU : (u : ℚ) / grid = QI.rup q) :
    (logFinish l u k).decode grid =
      QI.rnd (QI.add ⟨lpolyF (QI.rdn q) nLog - lremF (QI.rdn q) nLog,
        lpolyF (QI.rdn q) nLog + lremF (QI.rdn q) nLog + (QI.rup q - QI.rdn q) / QI.rdn q⟩
        (QI.smul (k.val : ℚ) L2)) := by
  let y := Z.diff l grid
  let z := Nat.add l grid
  let rem := Z.nat (Nat.mul 2 (Nat.pow y.magnitude 13))
  let rd := Nat.mul (Nat.pow z 11) (Nat.sub (Nat.mul z z) (Nat.mul y.magnitude y.magnitude))
  let pd := polyDen z
  let id := Nat.mul pd rd
  have hlq : (0 : ℚ) < l := divNat_pos hl
  have hgq : (0 : ℚ) < grid := divNat_pos grid_pos
  have hz : z ≠ 0 := by have := grid_pos; dsimp [z]; omega
  have hpd : pd ≠ 0 := Nat.mul_ne_zero (by decide) (pow_ne_zero _ hz)
  have hrd : rd ≠ 0 := by
    apply Nat.mul_ne_zero (pow_ne_zero _ hz)
    apply Nat.ne_of_gt (Nat.sub_pos_of_lt ?_)
    change (Z.diff l grid).magnitude * (Z.diff l grid).magnitude < (l + grid) * (l + grid)
    simpa only [pow_two] using grid_gap l hl
  have hid : id ≠ 0 := Nat.mul_ne_zero hpd hrd
  have hll : l ≠ 0 := Nat.ne_of_gt hl
  have hdl : Nat.mul id l ≠ 0 := Nat.mul_ne_zero hid hll
  have hf : Nat.mul (Nat.mul id l) constantDen ≠ 0 := Nat.mul_ne_zero hdl (by decide)
  have hc : constantDen ≠ 0 := by decide
  have hp : (((poly false y z).mulNat 2).val : ℚ) / pd = lpolyF (QI.rdn q) nLog := by
    rw [Z.val_mulNat, Int.cast_mul]
    change ((poly false y z).val : ℚ) * 2 / pd = _
    rw [mul_comm _ (2 : ℚ), mul_div_assoc, poly_val _ _ _ hz, ← hL, lpolyF, ← log_coordinate]
    rfl
  have he : (rem.val : ℚ) / rd = lremF (QI.rdn q) nLog := by
    rw [← hL]
    exact log_remainder l hl
  have hdelta : ((Z.diff u l).val : ℚ) / l = (QI.rup q - QI.rdn q) / QI.rdn q := by
    rw [← hL, ← hU, Z.val_diff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    field_simp [hlq.ne', hgq.ne']
  have hneg : (rem.neg.val : ℚ) / rd = -(lremF (QI.rdn q) nLog) := by
    rw [Z.val_neg, Int.cast_neg, neg_div, he]
  change ((sumAt (sumAt (sumAt (pt ((poly false y z).mulNat 2)) pd ⟨rem.neg, rem⟩ rd)
      id ⟨Z.nat 0, Z.diff u l⟩ l) (Nat.mul id l)
      (smul k logTwoTicks) constantDen).rnd (Nat.mul (Nat.mul id l) constantDen)).decode grid = _
  rw [rnd_val _ _ hf, sumAt_val _ _ _ _ hdl hc, sumAt_val _ _ _ _ hid hll,
    sumAt_val _ _ _ _ hpd hrd, smul_int_val, logTwoTicks_val, pt_val, hp]
  congr 2
  simp only [decode, QI.add, QI.pt, hneg, he, hdelta, Z.val_nat, Int.cast_natCast,
    Int.cast_zero, Nat.cast_zero, zero_div, add_zero, sub_eq_add_neg]

private theorem logAt_val (n d : Nat) (k : ReductionWitness.Exponent)
    (hd : 0 < d) (hk : k.positive = 0 ∨ k.negative = 0)
    (hl : 0 < Nat.div (Nat.mul (ReductionWitness.scaled n d k).1 grid)
      (ReductionWitness.scaled n d k).2) :
    (logAt n d k).decode grid = logPos (ReductionWitness.decode n d) k.decode := by
  let m := ReductionWitness.scaled n d k
  let l := Nat.div (Nat.mul m.1 grid) m.2
  let u := Nat.div (Nat.add (Nat.mul m.1 grid) (Nat.sub m.2 1)) m.2
  let q := ReductionWitness.decode n d / pow2z k.decode
  have hdm : 0 < m.2 := ReductionWitness.scaled_den_pos hd k
  have hm : ReductionWitness.decode m.1 m.2 = q := ReductionWitness.scaled_val hd k hk
  have hL : (l : ℚ) / grid = QI.rdn q := (dec_down _ _ hdm).trans (congrArg QI.rdn hm)
  have hU : (u : ℚ) / grid = QI.rup q := (dec_up _ _ hdm).trans (congrArg QI.rup hm)
  have hR : 0 < QI.rdn q := hL ▸ div_pos (divNat_pos hl) (divNat_pos grid_pos)
  have hK : (Z.diff k.positive k.negative).val = k.decode := Z.val_diff _ _
  change (logFinish l u (Z.diff k.positive k.negative)).decode grid = _
  rw [logFinish_val l u _ hl q hL hU, hK]
  unfold logPos
  rw [ite_eq_right (not_le.mpr hR)]

theorem logTicks_val (n d : Nat) (w : ReductionWitness) (h : logWitnessOK n d w = true) :
    (logTicks n d w).decode grid = logI (ReductionWitness.decode n d) := by
  simp only [logWitnessOK, Bool.and_eq_true] at h
  have hd : 0 < d := Nat.blt_eq.mp h.1
  by_cases hn : n = 0
  · subst n
    simp [logTicks, ReductionWitness.decode, logI]
  · have hpos : 0 < ReductionWitness.decode n d :=
      div_pos (divNat_pos (Nat.pos_of_ne_zero hn)) (divNat_pos hd)
    have hb : Nat.beq n 0 = false := Bool.eq_false_iff.mpr (fun h' => hn (Nat.beq_eq.mp h'))
    have hw : w.valid n d = true ∧ logAtOK n d w = true := by
      simpa only [hb, Bool.cond_false, Bool.and_eq_true] using h.2
    have hl := hw.2
    simp only [logAtOK, Nat.blt_eq] at hl
    simp only [logTicks, hb, cond_false, logI, if_neg (not_le.mpr hpos)]
    rw [logAt_val _ _ _ hd (ReductionWitness.reduce_one_zero n d w) hl,
      ReductionWitness.reduce_sound hw.1]

end Li2Lean.P0.CA.Contour.NatCheck
end
