/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.NatCheck.FixedArctan
public import Li2Lean.P0.CA.Contour.Eval

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

open TickInterval

def twiceGrid : Nat := Nat.mul 2 grid

structure EdgeTicks where
  g : TickInterval
  l : TickInterval
  a : TickInterval

def EdgeTicks.decode (e : EdgeTicks) : EV :=
  ⟨e.g.decode grid, e.l.decode twiceGrid, e.a.decode grid⟩

def edgeSquare (u y : Z) : Nat :=
  Nat.add (Nat.mul u.magnitude u.magnitude) (Nat.mul y.magnitude y.magnitude)

def edgeOK (u y : Z) (d : Nat) (w : ReductionWitness) : Bool :=
  logWitnessOK (edgeSquare u y) (Nat.mul d d) w

def edgeTicks (u y : Z) (d : Nat) (w : ReductionWitness) : EdgeTicks :=
  let l := logTicks (edgeSquare u y) (Nat.mul d d) w
  let a := atanTicks u y
  let t := smul u (l.sub (pt (Z.nat twiceGrid)))
  let v := smul (y.mulNat 2) a
  ⟨(t.add v).rnd (Nat.mul d twiceGrid), l, a⟩

private theorem twoGrid_pos : 0 < twiceGrid := by decide

private theorem grid_pos : 0 < grid := by decide

private theorem square_val (u y : Z) (d : Nat) :
    ReductionWitness.decode (edgeSquare u y) (Nat.mul d d) =
      ((u.val : ℚ) / d) ^ 2 + ((y.val : ℚ) / d) ^ 2 := by
  have hs (a : Z) : (a.magnitude : ℚ) ^ 2 = (a.val : ℚ) ^ 2 := by
    have h := congrArg (fun val : ℚ => val ^ 2) (val_div_abs a 1)
    simpa only [Nat.cast_one, div_one, sq_abs] using h.symm
  simp only [ReductionWitness.decode, edgeSquare, cast_natAdd, cast_natMul, ← pow_two, hs,
    div_pow, add_div]

private theorem half_decode (i : TickInterval) :
    i.decode twiceGrid = QI.smul (1 / 2) (i.decode grid) := by
  rw [QI.smul, if_pos (by norm_num : (0 : ℚ) ≤ 1 / 2)]
  simp only [decode, twiceGrid, cast_natMul, Nat.cast_ofNat]
  congr 1 <;> ring

private theorem atan_ratio (u y : Z) {d : Nat} (hd : 0 < d) :
    (u.val : ℚ) / (y.val : ℚ) = ((u.val : ℚ) / d) / ((y.val : ℚ) / d) := by
  have hdq := divNat_ne (Nat.ne_of_gt hd)
  by_cases hy : (y.val : ℚ) = 0
  · simp [hy]
  · field_simp [hdq, hy]

private theorem double_weight (a : TickInterval) (y : Z) (d : Nat) :
    (a.smul (y.mulNat 2)).decode (Nat.mul d twiceGrid) =
      QI.smul ((y.val : ℚ) / d) (a.decode grid) := by
  have hden : Nat.mul d twiceGrid = Nat.mul (Nat.mul 2 d) grid := by
    change d * (2 * grid) = (2 * d) * grid
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  rw [hden]
  by_cases hd : d = 0
  · subst d
    simp [decode, QI.smul]
  have hd' := Nat.pos_of_ne_zero hd
  have h2d : 0 < Nat.mul 2 d := Nat.mul_pos (by decide) hd'
  rw [smul_val _ _ _ _ h2d]
  congr 1
  simp only [Z.val_mulNat, Int.cast_mul, Int.cast_natCast, cast_natMul, Nat.cast_ofNat]
  change (y.val : ℚ) * 2 / (2 * (d : ℚ)) = (y.val : ℚ) / d
  rw [mul_comm (2 : ℚ) (d : ℚ), mul_div_mul_right _ _ (by norm_num : (2 : ℚ) ≠ 0)]

theorem edgeTicks_val (u y : Z) (d : Nat) (w : ReductionWitness)
    (h : edgeOK u y d w = true) :
    (edgeTicks u y d w).decode = edge ((u.val : ℚ) / d) ((y.val : ℚ) / d) := by
  have hd2 : 0 < Nat.mul d d := Nat.blt_eq.mp (andTrue.mp h).1
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hd2)
  let l := logTicks (edgeSquare u y) (Nat.mul d d) w
  let a := atanTicks u y
  have hL : l.decode twiceGrid =
      QI.smul (1 / 2) (logI (((u.val : ℚ) / d) ^ 2 + ((y.val : ℚ) / d) ^ 2)) := by
    rw [half_decode, logTicks_val _ _ _ h, square_val]
  have hA : a.decode grid = atanI (((u.val : ℚ) / d) / ((y.val : ℚ) / d)) := by
    rw [atanTicks_val, atan_ratio _ _ hd]
  have hone : (pt (Z.nat twiceGrid)).decode twiceGrid = QI.pt 1 := by
    rw [pt_val, Z.val_nat, Int.cast_natCast, div_self (divNat_ne (Nat.ne_of_gt twoGrid_pos))]
  have hnd : Nat.mul d twiceGrid ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hd twoGrid_pos)
  change EV.mk (((smul u (l.sub (pt (Z.nat twiceGrid)))).add
      (smul (y.mulNat 2) a)).rnd (Nat.mul d twiceGrid) |>.decode grid)
      (l.decode twiceGrid) (a.decode grid) = _
  rw [rnd_val _ _ hnd, add_val, smul_val _ _ _ _ hd, sub_val, hone, double_weight, hL, hA]
  rfl

def edgeDerivativeTicks (xp yp : Z) (e : EdgeTicks) : TickInterval :=
  (e.l.smul xp).add (e.a.smul (yp.mulNat 2))

theorem edgeDerivativeTicks_val (xp yp : Z) (d : Nat) (e : EdgeTicks) (hd : 0 < d) :
    (edgeDerivativeTicks xp yp e).decode (Nat.mul d twiceGrid) =
      QI.add (QI.smul ((xp.val : ℚ) / d) e.decode.l) (QI.smul ((yp.val : ℚ) / d) e.decode.a) := by
  rw [edgeDerivativeTicks, add_val, smul_val _ _ _ _ hd, double_weight]
  rfl

end Li2Lean.P0.CA.Contour.NatCheck
end
