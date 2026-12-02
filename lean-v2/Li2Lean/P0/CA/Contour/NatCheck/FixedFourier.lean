/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.NatCheck.FixedArithmetic
public import Li2Lean.P0.CA.Contour.Eval

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

open TickInterval

def coeffDen : Nat := 1000000000000000000000000000000

theorem coefficientNat (x n d factor : Nat) (hf : factor ≠ 0)
    (hx : Nat.mul n factor = x) (hd : Nat.mul d factor = coeffDen) :
    ((Z.nat x).val : ℚ) / coeffDen = (n : ℚ) / d := by
  rw [← hx, ← hd, Z.val_nat, Int.cast_natCast, cast_natMul, cast_natMul,
    mul_div_mul_right _ _ (divNat_ne hf)]

theorem coefficientNeg (x n d factor : Nat) (hf : factor ≠ 0)
    (hx : Nat.mul n factor = x) (hd : Nat.mul d factor = coeffDen) :
    ((Z.negNat x).val : ℚ) / coeffDen = -(n : ℚ) / d := by
  have he := congrArg Neg.neg (coefficientNat x n d factor hf hx hd)
  simpa only [Z.val_negNat, Int.cast_neg, Z.val_nat, Int.cast_natCast, neg_div] using he

structure FourierTicks where
  idx : Nat
  den0 : Nat
  den1 : Nat
  c0 : Z
  c1 : Z
  s0 : Z
  s1 : Z
  v : TickInterval
  d : TickInterval

def FourierTicks.decode (f : FourierTicks) : FS :=
  ⟨(f.c0.val : ℚ) / f.den0, (f.c1.val : ℚ) / f.den1,
   (f.s0.val : ℚ) / f.den0, (f.s1.val : ℚ) / f.den1,
   f.v.decode grid, f.d.decode grid⟩

def fourierInit (c s : Z) (d : Nat) : FourierTicks :=
  ⟨0, 1, d, Z.nat 1, c, Z.nat 0, s, zero, zero⟩

def fourierStep (c : Z) (d : Nat) (f : FourierTicks) (b : TickInterval) : FourierTicks :=
  let i := Nat.succ f.idx
  let a := c.mulNat 2
  let sq := Nat.mul d d
  let k := Nat.mul f.den1 coeffDen
  ⟨i, f.den1, Nat.mul f.den1 d,
   f.c1, (a.mul f.c1).sub (f.c0.mulNat sq), f.s1, (a.mul f.s1).sub (f.s0.mulNat sq),
   (sumAt f.v grid (b.smul f.c1) k).rnd (Nat.mul grid k),
   (sumAt f.d grid (b.smul (f.s1.mulNat i)) k).rnd (Nat.mul grid k)⟩

def runFourier (c s : Z) (d : Nat) (coefficients : List TickInterval) : FourierTicks :=
  coefficients.foldl (fourierStep c d) (fourierInit c s d)

private theorem recurrence_val (c x y : Z) (d p : Nat) (hd : 0 < d) (hp : 0 < p) :
    (((c.mulNat 2).mul y).sub (x.mulNat (Nat.mul d d))).val / (Nat.mul (Nat.mul p d) d : ℚ) =
      2 * ((c.val : ℚ) / d) * ((y.val : ℚ) / Nat.mul p d) - ((x.val : ℚ) / p) := by
  push_cast [Z.val_sub, Z.val_mul, Z.val_mulNat]
  simp only [cast_natMul]
  have hdq := (divNat_pos hd).ne'
  have hpq := (divNat_pos hp).ne'
  field_simp [hdq, hpq] <;> ring

private theorem fourierStep_val (c : Z) (d : Nat) (f : FourierTicks) (b : TickInterval)
    (hd : 0 < d) (hf : 0 < f.den0) (hrel : f.den1 = Nat.mul f.den0 d) :
    (fourierStep c d f b).decode =
      let t := f.decode
      ⟨t.c1, 2 * ((c.val : ℚ) / d) * t.c1 - t.c0,
       t.s1, 2 * ((c.val : ℚ) / d) * t.s1 - t.s0,
       QI.rnd (QI.add t.v (QI.smul t.c1 (b.decode coeffDen))),
       QI.rnd (QI.add t.d (QI.smul ((f.idx + 1 : Nat) * t.s1) (b.decode coeffDen)))⟩ := by
  have hdf : 0 < f.den1 := hrel ▸ Nat.mul_pos hf hd
  have hdr := Nat.ne_of_gt hdf
  have hcd : 0 < coeffDen := by decide
  have hcoef : Nat.mul f.den1 coeffDen ≠ 0 := Nat.mul_ne_zero hdr hcd.ne'
  have hgrid : grid ≠ 0 := by decide
  have hscale : Nat.mul grid (Nat.mul f.den1 coeffDen) ≠ 0 := Nat.mul_ne_zero hgrid hcoef
  have index_val : ((((f.s1.mulNat (Nat.succ f.idx)).val : Int) : ℚ) / f.den1) =
      ((f.idx + 1 : Nat) : ℚ) * ((f.s1.val : ℚ) / f.den1) := by
    simp [Z.val_mulNat, Nat.succ_eq_add_one, mul_div_assoc, mul_comm (f.s1.val : ℚ)]
  dsimp only [fourierStep, FourierTicks.decode]
  rw [rnd_val _ _ hscale, rnd_val _ _ hscale, sumAt_val _ _ _ _ hgrid hcoef, sumAt_val _ _ _ _ hgrid hcoef,
    smul_val _ _ _ _ hdf, smul_val _ _ _ _ hdf, index_val]
  rw [hrel, recurrence_val _ _ _ _ _ hd hf, recurrence_val _ _ _ _ _ hd hf]

private theorem fourierFold_spec (c s : Z) (d : Nat) (hd : 0 < d)
    (rows : List TickInterval) (f : FourierTicks)
    (h0 : 0 < f.den0) (h1 : f.den1 = Nat.mul f.den0 d)
    (hf : f.decode = fstate ((c.val : ℚ) / d) ((s.val : ℚ) / d) f.idx)
    (hr : ∀ j < rows.length, (rows.getD j zero).decode coeffDen =
      bLit.getD (f.idx + j) (QI.pt 0)) :
    let t := rows.foldl (fourierStep c d) f
    t.idx = f.idx + rows.length ∧ t.decode = fstate ((c.val : ℚ) / d) ((s.val : ℚ) / d) t.idx := by
  induction rows generalizing f with
  | nil => simpa using hf
  | cons a rows ih =>
    let t := fourierStep c d f a
    have hi : t.idx = f.idx + 1 := rfl
    have hb : a.decode coeffDen = bLit.getD f.idx (QI.pt 0) := by
      simpa using hr 0 (by simp)
    have ht : t.decode = fstate ((c.val : ℚ) / d) ((s.val : ℚ) / d) t.idx := by
      rw [hi, fstate, ← hf, fourierStep_val _ _ _ _ hd h0 h1, hb]
      simp only [Nat.cast_add, Nat.cast_one, QI.pt]
    have hnext : 0 < t.den0 := by change 0 < f.den1; rw [h1]; exact Nat.mul_pos h0 hd
    have hrest : ∀ j < rows.length, (rows.getD j zero).decode coeffDen =
      bLit.getD (t.idx + j) (QI.pt 0) := by
      intro j hj
      simpa [hi, Nat.add_assoc, Nat.add_comm 1 j] using hr (j + 1) (by simpa using hj)
    simpa [t, hi, Nat.add_assoc, Nat.add_comm 1 rows.length] using ih t hnext rfl ht hrest

theorem runFourier_val (c s : Z) (d : Nat) (hd : 0 < d) (rows : List TickInterval)
    (hn : rows.length = 48) (hc : rows.map (fun x => x.decode coeffDen) = bLit) :
    (runFourier c s d rows).decode = fstate ((c.val : ℚ) / d) ((s.val : ℚ) / d) 48 := by
  let i := fourierInit c s d
  have hinit : i.decode = fstate ((c.val : ℚ) / d) ((s.val : ℚ) / d) i.idx := by
    simp [i, fourierInit, FourierTicks.decode, fstate]
  have hh (j : Nat) (hj : j < rows.length) : (rows.getD j zero).decode coeffDen =
      bLit.getD (i.idx + j) (QI.pt 0) := by
    have he := congrArg (fun l : List QI => l.getD j (QI.pt 0)) hc
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hj), List.getElem_map] at he
    rw [List.getD_eq_getElem _ _ hj]
    simpa [i, fourierInit] using he
  have h := fourierFold_spec c s d hd rows i Nat.one_pos (Nat.one_mul d).symm hinit hh
  obtain ⟨hi, hv⟩ := h
  change (rows.foldl (fourierStep c d) i).idx = 0 + rows.length at hi
  rw [Nat.zero_add, hn] at hi
  rw [hi] at hv
  exact hv

end Li2Lean.P0.CA.Contour.NatCheck
end
