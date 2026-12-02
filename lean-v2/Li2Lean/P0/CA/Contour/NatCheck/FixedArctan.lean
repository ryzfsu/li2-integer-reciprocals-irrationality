/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.NatCheck.FixedSeries

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

open TickInterval

def atanAnchor : Nat → TickInterval
  | 0 => zero
  | 1 => ⟨Z.nat 244978663126864154172, Z.nat 244978663126864154174⟩
  | 2 => ⟨Z.nat 463647609000806116214, Z.nat 463647609000806116215⟩
  | _ => ⟨Z.nat 643501108793284386802, Z.nat 643501108793284386803⟩

def atanK (n d : Nat) : Nat :=
  let x := Nat.mul 8 n
  cond (Nat.blt x (Nat.mul 1 d)) 0 <|
  cond (Nat.blt x (Nat.mul 3 d)) 1 <|
  cond (Nat.blt x (Nat.mul 5 d)) 2 3

def atanSeriesFinish (l u : Z) (scale : Nat) : TickInterval × Nat :=
  let p := poly true l scale
  let pd := polyDen scale
  let e := Z.nat (Nat.pow l.magnitude 13)
  let ed := Nat.mul 13 (Nat.pow scale 13)
  let series := sumAt (pt p) pd ⟨e.neg, e⟩ ed
  let sd := Nat.mul pd ed
  (sumAt series sd ⟨Z.nat 0, u.sub l⟩ scale, Nat.mul sd scale)

def atanSeriesAt (a : Z) (b : Nat) : TickInterval × Nat :=
  atanSeriesFinish (down a b) (up a b) grid

def atanShift (n d : Nat) : TickInterval × Nat :=
  let k := atanK n d
  let a := Z.diff (Nat.mul 4 n) (Nat.mul k d)
  let b := Nat.add (Nat.mul 4 d) (Nat.mul k n)
  let s := atanSeriesAt a b
  (sumAt (atanAnchor k) constantDen s.1 s.2, Nat.mul constantDen s.2)

def piTicks : TickInterval := ⟨Z.nat 314159265358979323846, Z.nat 314159265358979323847⟩
def piDen : Nat := 100000000000000000000
def piHalfDen : Nat := Nat.mul 2 piDen

def reciprocalAtan (n d : Nat) : TickInterval × Nat :=
  let a := atanShift d n
  (sumAt piTicks piHalfDen a.1.neg a.2, Nat.mul piHalfDen a.2)

def atanNonnegative (n d : Nat) : TickInterval × Nat :=
  cond (Nat.blt d n) (reciprocalAtan n d) (atanShift n d)

def atanTicks (n d : Z) : TickInterval :=
  let m := n.magnitude
  let p := d.magnitude
  cond (cond (Nat.beq m 0) true (Nat.beq p 0)) zero <|
    let interval := atanNonnegative m p
    (cond (Z.productNegative n.negative d.negative) interval.1.neg interval.1).rnd interval.2

private theorem grid_ne : grid ≠ 0 := by decide
private theorem constant_ne : constantDen ≠ 0 := by decide

theorem piTicks_val : piTicks.decode piDen = PI := by
  norm_num [piTicks, piDen, TickInterval.decode, PI]

private theorem piHalf_val : piTicks.decode piHalfDen = QI.smul (1 / 2) PI := by
  have hj : (0 : ℚ) ≤ 1 / 2 := by norm_num
  rw [← piTicks_val, QI.smul, if_pos hj]
  simp only [decode, piHalfDen, cast_natMul, Nat.cast_ofNat]
  congr 1 <;> ring

private theorem anchor_val (k : Nat) : (atanAnchor k).decode constantDen = atTab k := by
  rcases k with _ | _ | _ | k
  · exact zero_val _
  all_goals norm_num [atanAnchor, atTab, decode, constantDen]

private theorem atanK_val (n d : Nat) (hd : 0 < d) :
    atanK n d = atIdx (ReductionWitness.decode n d) := by
  have h (i : Nat) : Nat.blt (Nat.mul 8 n) (Nat.mul i d) = true ↔
      ReductionWitness.decode n d < (i : ℚ) / 8 := by
    rw [Nat.blt_eq, ReductionWitness.decode, div_lt_div_iff₀ (divNat_pos hd) (by norm_num)]
    change 8 * n < i * d ↔ (n : ℚ) * 8 < (i : ℚ) * d
    rw [mul_comm (n : ℚ) 8]
    exact_mod_cast (Iff.rfl : 8 * n < i * d ↔ 8 * n < i * d)
  have branch (i : Nat) (a b : Nat) :
      cond (Nat.blt (Nat.mul 8 n) (Nat.mul i d)) a b =
        if ReductionWitness.decode n d < (i : ℚ) / 8 then a else b := by
    by_cases hh : ReductionWitness.decode n d < (i : ℚ) / 8
    · rw [(h i).mpr hh, Bool.cond_true, ite_eq_left hh]
    · have hn : Nat.blt (Nat.mul 8 n) (Nat.mul i d) = false :=
        Bool.eq_false_iff.mpr (fun ht => hh ((h i).mp ht))
      rw [hn, Bool.cond_false, ite_eq_right hh]
  unfold atanK atIdx
  dsimp only
  rw [branch, branch, branch]
  rfl

private theorem series_den_ne (a : Z) (b : Nat) : (atanSeriesAt a b).2 ≠ 0 :=
  Nat.mul_ne_zero
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (pow_ne_zero _ grid_ne))
      (Nat.mul_ne_zero (by decide) (pow_ne_zero _ grid_ne))) grid_ne

private theorem atanSeriesFinish_val (l u : Z) (s : Nat) (hs : s ≠ 0) (r : ℚ)
    (hL : (l.val : ℚ) / s = QI.rdn r) (hU : (u.val : ℚ) / s = QI.rup r) :
    (atanSeriesFinish l u s).1.decode (atanSeriesFinish l u s).2 = atser r := by
  let e := Z.nat (Nat.pow l.magnitude 13)
  let ed := Nat.mul 13 (Nat.pow s 13)
  let pd := polyDen s
  have hp : ((poly true l s).val : ℚ) / pd = sprF (QI.rdn r) nAtan := by
    rw [poly_val _ _ _ hs, hL]
    rfl
  have he : (e.val : ℚ) / ed = sremF (QI.rdn r) nAtan := by
    rw [sremF_eq, srem, ← hL, val_div_abs]
    have hn : 2 * nAtan + 1 = 13 := rfl
    rw [show (2 : ℚ) * (nAtan : ℚ) + 1 = 13 by norm_num [nAtan], hn]
    simp only [e, ed, Z.val_nat, Int.cast_natCast, cast_natMul, cast_natPow, Nat.cast_ofNat,
      div_pow, div_div, mul_comm]
  have hdelta : ((u.sub l).val : ℚ) / s = QI.rup r - QI.rdn r := by
    rw [Z.val_sub, Int.cast_sub, sub_div, hU, hL]
  have hpd : pd ≠ 0 := Nat.mul_ne_zero (by decide) (pow_ne_zero _ hs)
  have hed : ed ≠ 0 := Nat.mul_ne_zero (by decide) (pow_ne_zero _ hs)
  have hn : (e.neg.val : ℚ) / ed = -sremF (QI.rdn r) nAtan := by
    rw [Z.val_neg, Int.cast_neg, neg_div, he]
  have hz : ((Z.nat 0).val : ℚ) / s = 0 := by simp
  have hBounds : (⟨e.neg, e⟩ : TickInterval).decode ed = ⟨-sremF (QI.rdn r) nAtan, sremF (QI.rdn r) nAtan⟩ :=
    congrArg₂ QI.mk hn he
  have hS : (⟨Z.nat 0, u.sub l⟩ : TickInterval).decode s = ⟨0, QI.rup r - QI.rdn r⟩ :=
    congrArg₂ QI.mk hz hdelta
  let sd := Nat.mul pd ed
  have hsd : sd ≠ 0 := Nat.mul_ne_zero hpd hed
  change (sumAt (sumAt (pt (poly true l s)) pd ⟨e.neg, e⟩ ed) sd
    ⟨Z.nat 0, u.sub l⟩ s).decode (Nat.mul sd s) = _
  rw [sumAt_val _ _ _ _ hsd hs,
    sumAt_val _ _ _ _ hpd hed, pt_val, hp, hBounds, hS]
  simp only [atser, QI.add, QI.pt, add_zero, sub_eq_add_neg]

private theorem atanSeries_val (a : Z) (b : Nat) (hb : b ≠ 0) :
    (atanSeriesAt a b).1.decode (atanSeriesAt a b).2 = atser ((a.val : ℚ) / b) :=
  atanSeriesFinish_val (down a b) (up a b) grid grid_ne _ (down_val a hb) (up_val a hb)

private theorem atanShift_den_ne (n d : Nat) : (atanShift n d).2 ≠ 0 :=
  Nat.mul_ne_zero constant_ne (series_den_ne _ _)

private theorem atanShift_val (n d : Nat) (hd : 0 < d) :
    (atanShift n d).1.decode (atanShift n d).2 = atanS (ReductionWitness.decode n d) := by
  let k := atanK n d
  let a := Z.diff (Nat.mul 4 n) (Nat.mul k d)
  let b := Nat.add (Nat.mul 4 d) (Nat.mul k n)
  have hb : 0 < b := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hd) (Nat.le_add_right _ _)
  have hShift : ((a.val : ℚ) / b) = (ReductionWitness.decode n d - (k : ℚ) / 4) /
      (1 + ReductionWitness.decode n d * ((k : ℚ) / 4)) := by
    simp only [a, b, Z.val_diff, Int.cast_sub, Int.cast_natCast, cast_natMul, cast_natAdd,
      Nat.cast_ofNat, ReductionWitness.decode]
    have hdq := divNat_ne (Nat.ne_of_gt hd)
    field_simp
  change (sumAt (atanAnchor k) constantDen (atanSeriesAt a b).1 (atanSeriesAt a b).2).decode
    (Nat.mul constantDen (atanSeriesAt a b).2) = _
  rw [sumAt_val _ _ _ _ constant_ne (series_den_ne _ _), anchor_val,
    atanSeries_val a b (Nat.ne_of_gt hb), hShift]
  have hk : k = atIdx (ReductionWitness.decode n d) := atanK_val n d hd
  rw [hk]
  rfl

private theorem atanNonnegative_den_ne (n d : Nat) : (atanNonnegative n d).2 ≠ 0 := by
  unfold atanNonnegative
  cases Nat.blt d n
  · exact atanShift_den_ne _ _
  · exact Nat.mul_ne_zero (by decide) (atanShift_den_ne _ _)

private theorem atanNonnegative_val (n d : Nat) (hd : 0 < d) :
    (atanNonnegative n d).1.decode (atanNonnegative n d).2 =
      atanP (ReductionWitness.decode n d) := by
  have h : Nat.blt d n = true ↔ 1 < ReductionWitness.decode n d := by
    rw [Nat.blt_eq, ReductionWitness.decode, lt_div_iff₀ (divNat_pos hd), one_mul]
    exact_mod_cast (Iff.rfl : d < n ↔ d < n)
  unfold atanNonnegative atanP
  by_cases hb : Nat.blt d n = true
  · rw [hb, Bool.cond_true, ite_eq_left (h.mp hb)]
    have hn := Nat.lt_trans hd (Nat.blt_eq.mp hb)
    simp only [reciprocalAtan]
    rw [sumAt_val _ _ _ _ (by decide) (atanShift_den_ne _ _), piHalf_val,
      neg_val, atanShift_val _ _ hn]
    simp [ReductionWitness.decode, div_div_eq_mul_div, QI.add, QI.sub, QI.neg, sub_eq_add_neg]
  · have hf : Nat.blt d n = false := Bool.eq_false_iff.mpr hb
    rw [hf, Bool.cond_false, ite_eq_right (fun h' => hb (h.mpr h')), atanShift_val _ _ hd]

private theorem atanI_zero : atanI 0 = QI.pt 0 := by
  have h8 : (0 : ℚ) < 1 / 8 := by norm_num
  have h1 : ¬ (1 : ℚ) < 0 := by norm_num
  have hz : QI.rdn 0 = 0 := by
    unfold QI.rdn
    rw [show (0 : ℚ).num = 0 from rfl, Int.zero_mul, Int.zero_ediv, Int.cast_zero, zero_div]
  have hu : QI.rup 0 = 0 := by rw [QI.rup, neg_zero, hz, neg_zero]
  have ht : atanP 0 = QI.pt 0 := by
    rw [atanP, ite_eq_right h1]
    unfold atanS atIdx
    rw [ite_eq_left h8]
    simp only [Nat.cast_zero, zero_div, sub_zero, zero_mul, add_zero, div_one, atTab]
    unfold atser sprF sremF
    simp only [hz, hu, zero_mul, abs_zero, zero_div, zero_sub, add_zero, neg_zero, QI.pt, QI.add]
  rw [atanI, ite_eq_right (lt_irrefl (0 : ℚ)), ht]
  exact congrArg₂ QI.mk hz hu

theorem atanTicks_val (n d : Z) :
    (atanTicks n d).decode grid = atanI ((n.val : ℚ) / (d.val : ℚ)) := by
  obtain ⟨sn, m⟩ := n
  obtain ⟨sd, p⟩ := d
  by_cases hm : m = 0
  · subst m
    cases sn <;> simp [atanTicks, Z.val, atanI_zero]
  by_cases hp : p = 0
  · subst p
    cases sd <;> simp [atanTicks, Z.val, atanI_zero]
  have hm0 : Nat.beq m 0 = false := Bool.eq_false_iff.mpr (fun h => hm (Nat.beq_eq.mp h))
  have hp0 : Nat.beq p 0 = false := Bool.eq_false_iff.mpr (fun h => hp (Nat.beq_eq.mp h))
  have hn : 0 < (m : ℚ) / p :=
    div_pos (divNat_pos (Nat.pos_of_ne_zero hm)) (divNat_pos (Nat.pos_of_ne_zero hp))
  cases sn <;> cases sd <;>
    simp [atanTicks, Z.productNegative, hm0, hp0, Z.val, Int.negOfNat_eq, div_neg, neg_div, atanI,
      hn, not_lt.mpr hn.le, rnd_val _ _ (atanNonnegative_den_ne m p),
      atanNonnegative_val _ _ (Nat.pos_of_ne_zero hp), ReductionWitness.decode] at *

end Li2Lean.P0.CA.Contour.NatCheck
end
