/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G001.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G001082F01U : Rat := ((23057939192167029202741 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082F01LogArgument : Rat := ((600161587340580289639130834205112294081913081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082F01AtanArgument : Rat := ((23057939192167029202741 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082F01U_exact : q11EdgeS005G001082X + frequencyEdge 1 = q11EdgeS005G001082F01U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 2 + (3 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (23057939192167029202741 : Int) * 7612193800686790045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X + frequencyEdge 1) = N3.frac (23057939192167029202741) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082F01U = N3.frac (23057939192167029202741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23057939192167029202741 : Int) * 7612193800686790045000 = (23057939192167029202741 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X + frequencyEdge 1) = q11EdgeS005G001082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082F01LogArgument_exact : q11EdgeS005G001082F01U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082F01LogArgument := by
  have hBridge1 : q11EdgeS005G001082F01U = N3.frac (23057939192167029202741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23057939192167029202741 : Int) * (23057939192167029202741 : Int) * (57945494459214397845373122565911102025000000 : Int) = (531668559789672311264208334205112294081913081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F01U * q11EdgeS005G001082F01U) = N3.frac (531668559789672311264208334205112294081913081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01U ^ 2) = (q11EdgeS005G001082F01U * q11EdgeS005G001082F01U) := pow_two q11EdgeS005G001082F01U
  have hBridge8 : (q11EdgeS005G001082F01U ^ 2) = N3.frac (531668559789672311264208334205112294081913081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2317819778368575913814924902636444081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1655210289370000000 : Int) * (1655210289370000000 : Int) * (2317819778368575913814924902636444081 : Int) = (2739721102036319134996900000000000000 : Int) * 1522438760137358009 * 1522438760137358009 := by decide +kernel
  have hBridge14 : (q11EdgeS005G001082Y * q11EdgeS005G001082Y) = N3.frac (2739721102036319134996900000000000000) (2317819778368575913814924902636444081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G001082Y ^ 2) = (q11EdgeS005G001082Y * q11EdgeS005G001082Y) := pow_two q11EdgeS005G001082Y
  have hBridge16 : (q11EdgeS005G001082Y ^ 2) = N3.frac (2739721102036319134996900000000000000) (2317819778368575913814924902636444081) := hBridge15.trans hBridge14
  have hInt17 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2317819778368575913814924902636444081 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((531668559789672311264208334205112294081913081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (600161587340580289639130834205112294081913081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082F01U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (600161587340580289639130834205112294081913081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082F01LogArgument = N3.frac (600161587340580289639130834205112294081913081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (600161587340580289639130834205112294081913081 : Int) * 57945494459214397845373122565911102025000000 = (600161587340580289639130834205112294081913081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082F01U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082F01AtanArgument_exact : q11EdgeS005G001082F01U / q11EdgeS005G001082Y = q11EdgeS005G001082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G001082F01U = N3.frac (23057939192167029202741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (23057939192167029202741 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (23057939192167029202741 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F01U / q11EdgeS005G001082Y) = N3.frac (23057939192167029202741) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082F01AtanArgument = N3.frac (23057939192167029202741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (23057939192167029202741 : Int) * 8276051446850000000000 = (23057939192167029202741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082F01U / q11EdgeS005G001082Y) = q11EdgeS005G001082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082F01LogK : Int := 3
def q11EdgeS005G001082F01LogDown : Rat := ((1423502918527 : Rat) / 1099511627776)
def q11EdgeS005G001082F01LogUp : Rat := ((11121116551 : Rat) / 8589934592)
def q11EdgeS005G001082F01LogY : Rat := ((323991290751 : Rat) / 2523014546303)
theorem q11EdgeS005G001082F01LogK_exact : logRed q11EdgeS005G001082F01LogArgument = q11EdgeS005G001082F01LogK := by
  have hBridge1 : q11EdgeS005G001082F01LogArgument = N3.frac (600161587340580289639130834205112294081913081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (26375515583950393388531808690706382690221321 : Int) * 600161587340580289639130834205112294081913081 + (-273180364539501966401595885050336388965037319 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082F01LogArgument.num = (600161587340580289639130834205112294081913081 : Int) ∧ q11EdgeS005G001082F01LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (26375515583950393388531808690706382690221321) (-273180364539501966401595885050336388965037319) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 600161587340580289639130834205112294081913081 := by decide +kernel
  have hInt6 : (600161587340580289639130834205112294081913081 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 600161587340580289639130834205112294081913081 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 57945494459214397845373122565911102025000000 := by decide +kernel
  have hInt9 : (57945494459214397845373122565911102025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 57945494459214397845373122565911102025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (463563955673715182762984980527288816200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (600161587340580289639130834205112294081913081 : Int) * 1 * (463563955673715182762984980527288816200000000 : Int) = (600161587340580289639130834205112294081913081 : Int) * 57945494459214397845373122565911102025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F01LogArgument / pow2z (3 : Int)) = N3.frac (600161587340580289639130834205112294081913081) (463563955673715182762984980527288816200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (463563955673715182762984980527288816200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (600161587340580289639130834205112294081913081 : Int) * 3 ≤ (4 : Int) * 463563955673715182762984980527288816200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (463563955673715182762984980527288816200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 463563955673715182762984980527288816200000000 ≤ (600161587340580289639130834205112294081913081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 145 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 600161587340580289639130834205112294081913081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G001082F01LogDown_exact : rdn (q11EdgeS005G001082F01LogArgument / pow2z q11EdgeS005G001082F01LogK) = q11EdgeS005G001082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G001082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F01LogArgument = N3.frac (600161587340580289639130834205112294081913081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (463563955673715182762984980527288816200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (600161587340580289639130834205112294081913081 : Int) * 1 * (463563955673715182762984980527288816200000000 : Int) = (600161587340580289639130834205112294081913081 : Int) * 57945494459214397845373122565911102025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F01LogArgument / pow2z q11EdgeS005G001082F01LogK) = N3.frac (600161587340580289639130834205112294081913081) (463563955673715182762984980527288816200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (463563955673715182762984980527288816200000000 : Nat) := by decide +kernel
  have hInt17 : (1423502918527 : Int) * 463563955673715182762984980527288816200000000 ≤ (600161587340580289639130834205112294081913081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (600161587340580289639130834205112294081913081 : Int) * 1099511627776 < ((1423502918527 : Int)+1) * 463563955673715182762984980527288816200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082F01LogArgument / pow2z q11EdgeS005G001082F01LogK)) = N3.frac (1423502918527) 1099511627776 := root129_rdn_cert (1423502918527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082F01LogDown = N3.frac (1423502918527) (1099511627776) := by simp only [q11EdgeS005G001082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1423502918527 : Int) * 1099511627776 = (1423502918527 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082F01LogArgument / pow2z q11EdgeS005G001082F01LogK)) = q11EdgeS005G001082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082F01LogUp_exact : rup (q11EdgeS005G001082F01LogArgument / pow2z q11EdgeS005G001082F01LogK) = q11EdgeS005G001082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G001082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F01LogArgument = N3.frac (600161587340580289639130834205112294081913081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (463563955673715182762984980527288816200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (600161587340580289639130834205112294081913081 : Int) * 1 * (463563955673715182762984980527288816200000000 : Int) = (600161587340580289639130834205112294081913081 : Int) * 57945494459214397845373122565911102025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F01LogArgument / pow2z q11EdgeS005G001082F01LogK) = N3.frac (600161587340580289639130834205112294081913081) (463563955673715182762984980527288816200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (463563955673715182762984980527288816200000000 : Nat) := by decide +kernel
  have hInt17 : ((1423502918528 : Int)-1) * 463563955673715182762984980527288816200000000 < (600161587340580289639130834205112294081913081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (600161587340580289639130834205112294081913081 : Int) * 1099511627776 ≤ (1423502918528 : Int) * 463563955673715182762984980527288816200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082F01LogArgument / pow2z q11EdgeS005G001082F01LogK)) = N3.frac (1423502918528) 1099511627776 := root129_rup_cert (1423502918528 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082F01LogUp = N3.frac (11121116551) (8589934592) := by simp only [q11EdgeS005G001082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1423502918528 : Int) * 8589934592 = (11121116551 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082F01LogArgument / pow2z q11EdgeS005G001082F01LogK)) = q11EdgeS005G001082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082F01LogY_exact : logCoordinate q11EdgeS005G001082F01LogDown = q11EdgeS005G001082F01LogY := by
  have hBridge1 : q11EdgeS005G001082F01LogDown = N3.frac (1423502918527) (1099511627776) := by simp only [q11EdgeS005G001082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1423502918527 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (323991290751 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082F01LogDown - (1 : Rat)) = N3.frac (323991290751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1423502918527 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2523014546303 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082F01LogDown + (1 : Rat)) = N3.frac (2523014546303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (323991290751 : Int) * 1099511627776 * (2523014546303 : Int) = (323991290751 : Int) * 1099511627776 * (2523014546303 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082F01LogDown - (1 : Rat)) / (q11EdgeS005G001082F01LogDown + (1 : Rat))) = N3.frac (323991290751) (2523014546303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082F01LogDown = ((q11EdgeS005G001082F01LogDown - (1 : Rat)) / (q11EdgeS005G001082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082F01LogDown = N3.frac (323991290751) (2523014546303) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (323991290751 : Int) * 2523014546303 = (323991290751 : Int) * 2523014546303 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082F01LogDown = q11EdgeS005G001082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082F01LogH0 : Rat := ((4046343188359818964155286895672961440726664442757841353523068980480547037188978557744499493453034831624064328067081378058726668 : Rat) / 4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865)
def q11EdgeS005G001082F01LogH1 : Rat := ((638477189722898334755454381289986073403781278528570692607376241258050044403401454084641579640126837409 : Rat) / 1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955)
def q11EdgeS005G001082F01LogH2 : Rat := ((20098355336049028262267836063440268784574353155877618768449083101293086835808 : Rat) / 99306861368662882429453657309773988902217788832958061807032563063851164609665)
def q11EdgeS005G001082F01LogH3 : Rat := ((451523783013849865409367608126095784942319301182775 : Rat) / 3120108832285865124537839718104893920253479358057037)
def q11EdgeS005G001082F01LogH4 : Rat := ((70966359617764353403941908 : Rat) / 630194637684796760165813091)
def q11EdgeS005G001082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082F01LogP1 : Rat := ((104970356482499018144001 : Rat) / 6365602400856532930967809)
def q11EdgeS005G001082F01LogP2 : Rat := ((11018775740062923641257790978637006202772288001 : Rat) / 40520893925790456162829087248115505457837394260481)
def q11EdgeS005G001082F01LogP3 : Rat := ((1156644817435117032752945247261784435185592888411743724301095262432001 : Rat) / 257939899658864629686892616389023347797968282683007952745539124841171856129)
def q11EdgeS005G001082F01LogP4 : Rat := ((121413418809799230583531580027421743601725659023326450178262309054521279253330793160488576001 : Rat) / 1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361)
def q11EdgeS005G001082F01LogP5 : Rat := ((12744809854223576888113908948460403526492400057222361863978405972290643310136524009814850619613768222604382450720001 : Rat) / 10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049)
def q11EdgeS005G001082F01LogP6 : Rat := ((1337827233699515210633553555651980445318410981204618276314002358874182749344374380057779571599735212545952283773453134082443552745148864001 : Rat) / 66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641)
theorem q11EdgeS005G001082F01LogH6_exact : hsum (q11EdgeS005G001082F01LogY ^ 2) 6 0 = q11EdgeS005G001082F01LogH6 := by
  have hBridge1 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge8 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082F01LogH5_exact : hsum (q11EdgeS005G001082F01LogY ^ 2) 5 1 = q11EdgeS005G001082F01LogH5 := by
  have hBridge1 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge8 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104970356482499018144001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6365602400856532930967809 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH6)) = q11EdgeS005G001082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 5 0 q11EdgeS005G001082F01LogH6 q11EdgeS005G001082F01LogH5 q11EdgeS005G001082F01LogH6_exact hBridge32
theorem q11EdgeS005G001082F01LogH4_exact : hsum (q11EdgeS005G001082F01LogY ^ 2) 4 2 = q11EdgeS005G001082F01LogH4 := by
  have hBridge1 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge8 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F01LogH4 = N3.frac (70966359617764353403941908) (630194637684796760165813091) := by simp only [q11EdgeS005G001082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70021626409421862240645899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104970356482499018144001 : Int) * (1 : Int) * (70021626409421862240645899 : Int) = (104970356482499018144001 : Int) * 6365602400856532930967809 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH5) = N3.frac (104970356482499018144001) (70021626409421862240645899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70021626409421862240645899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (630194637684796760165813091 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70021626409421862240645899 + (104970356482499018144001 : Int) * 9) * (630194637684796760165813091 : Int) = (70966359617764353403941908 : Int) * 9 * 70021626409421862240645899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH5)) = N3.frac (70966359617764353403941908) (630194637684796760165813091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (630194637684796760165813091 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (630194637684796760165813091 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (70966359617764353403941908 : Int) * 630194637684796760165813091 = (70966359617764353403941908 : Int) * 630194637684796760165813091 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH5)) = q11EdgeS005G001082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 4 1 q11EdgeS005G001082F01LogH5 q11EdgeS005G001082F01LogH4 q11EdgeS005G001082F01LogH5_exact hBridge32
theorem q11EdgeS005G001082F01LogH3_exact : hsum (q11EdgeS005G001082F01LogY ^ 2) 3 3 = q11EdgeS005G001082F01LogH3 := by
  have hBridge1 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge8 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F01LogH3 = N3.frac (451523783013849865409367608126095784942319301182775) (3120108832285865124537839718104893920253479358057037) := by simp only [q11EdgeS005G001082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F01LogH4 = N3.frac (70966359617764353403941908) (630194637684796760165813091) := by simp only [q11EdgeS005G001082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (630194637684796760165813091 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (445729833183695017791119959729270560036211336865291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104970356482499018144001 : Int) * (70966359617764353403941908 : Int) * (445729833183695017791119959729270560036211336865291 : Int) = (827707118593549659749664056689317843729709188212 : Int) * 6365602400856532930967809 * 630194637684796760165813091 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH4) = N3.frac (827707118593549659749664056689317843729709188212) (445729833183695017791119959729270560036211336865291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (445729833183695017791119959729270560036211336865291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3120108832285865124537839718104893920253479358057037 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 445729833183695017791119959729270560036211336865291 + (827707118593549659749664056689317843729709188212 : Int) * 7) * (3120108832285865124537839718104893920253479358057037 : Int) = (451523783013849865409367608126095784942319301182775 : Int) * 7 * 445729833183695017791119959729270560036211336865291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH4)) = N3.frac (451523783013849865409367608126095784942319301182775) (3120108832285865124537839718104893920253479358057037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3120108832285865124537839718104893920253479358057037 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3120108832285865124537839718104893920253479358057037 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (451523783013849865409367608126095784942319301182775 : Int) * 3120108832285865124537839718104893920253479358057037 = (451523783013849865409367608126095784942319301182775 : Int) * 3120108832285865124537839718104893920253479358057037 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH4)) = q11EdgeS005G001082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 3 2 q11EdgeS005G001082F01LogH4 q11EdgeS005G001082F01LogH3 q11EdgeS005G001082F01LogH4_exact hBridge32
theorem q11EdgeS005G001082F01LogH2_exact : hsum (q11EdgeS005G001082F01LogY ^ 2) 2 4 = q11EdgeS005G001082F01LogH2 := by
  have hBridge1 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge8 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F01LogH2 = N3.frac (20098355336049028262267836063440268784574353155877618768449083101293086835808) (99306861368662882429453657309773988902217788832958061807032563063851164609665) := by simp only [q11EdgeS005G001082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F01LogH3 = N3.frac (451523783013849865409367608126095784942319301182775) (3120108832285865124537839718104893920253479358057037) := by simp only [q11EdgeS005G001082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3120108832285865124537839718104893920253479358057037 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19861372273732576485890731461954797780443557766591612361406512612770232921933 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104970356482499018144001 : Int) * (451523783013849865409367608126095784942319301182775 : Int) * (19861372273732576485890731461954797780443557766591612361406512612770232921933 : Int) = (47396612463290355275420920297094200826159077857201281408514097704570782775 : Int) * 6365602400856532930967809 * 3120108832285865124537839718104893920253479358057037 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH3) = N3.frac (47396612463290355275420920297094200826159077857201281408514097704570782775) (19861372273732576485890731461954797780443557766591612361406512612770232921933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19861372273732576485890731461954797780443557766591612361406512612770232921933 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (99306861368662882429453657309773988902217788832958061807032563063851164609665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19861372273732576485890731461954797780443557766591612361406512612770232921933 + (47396612463290355275420920297094200826159077857201281408514097704570782775 : Int) * 5) * (99306861368662882429453657309773988902217788832958061807032563063851164609665 : Int) = (20098355336049028262267836063440268784574353155877618768449083101293086835808 : Int) * 5 * 19861372273732576485890731461954797780443557766591612361406512612770232921933 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH3)) = N3.frac (20098355336049028262267836063440268784574353155877618768449083101293086835808) (99306861368662882429453657309773988902217788832958061807032563063851164609665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99306861368662882429453657309773988902217788832958061807032563063851164609665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (99306861368662882429453657309773988902217788832958061807032563063851164609665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20098355336049028262267836063440268784574353155877618768449083101293086835808 : Int) * 99306861368662882429453657309773988902217788832958061807032563063851164609665 = (20098355336049028262267836063440268784574353155877618768449083101293086835808 : Int) * 99306861368662882429453657309773988902217788832958061807032563063851164609665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH3)) = q11EdgeS005G001082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 2 3 q11EdgeS005G001082F01LogH3 q11EdgeS005G001082F01LogH2 q11EdgeS005G001082F01LogH3_exact hBridge32
theorem q11EdgeS005G001082F01LogH1_exact : hsum (q11EdgeS005G001082F01LogY ^ 2) 1 5 = q11EdgeS005G001082F01LogH1 := by
  have hBridge1 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge8 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F01LogH1 = N3.frac (638477189722898334755454381289986073403781278528570692607376241258050044403401454084641579640126837409) (1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955) := by simp only [q11EdgeS005G001082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F01LogH2 = N3.frac (20098355336049028262267836063440268784574353155877618768449083101293086835808) (99306861368662882429453657309773988902217788832958061807032563063851164609665) := by simp only [q11EdgeS005G001082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99306861368662882429453657309773988902217788832958061807032563063851164609665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (632147995149887326217162734723764562189454668897290177930876165556737331367971180129291400538165273985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104970356482499018144001 : Int) * (20098355336049028262267836063440268784574353155877618768449083101293086835808 : Int) * (632147995149887326217162734723764562189454668897290177930876165556737331367971180129291400538165273985 : Int) = (2109731524337002846097215522073837071442203210426838225500025233770904345143424651783393033987187808 : Int) * 6365602400856532930967809 * 99306861368662882429453657309773988902217788832958061807032563063851164609665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH2) = N3.frac (2109731524337002846097215522073837071442203210426838225500025233770904345143424651783393033987187808) (632147995149887326217162734723764562189454668897290177930876165556737331367971180129291400538165273985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (632147995149887326217162734723764562189454668897290177930876165556737331367971180129291400538165273985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 632147995149887326217162734723764562189454668897290177930876165556737331367971180129291400538165273985 + (2109731524337002846097215522073837071442203210426838225500025233770904345143424651783393033987187808 : Int) * 3) * (1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955 : Int) = (638477189722898334755454381289986073403781278528570692607376241258050044403401454084641579640126837409 : Int) * 3 * 632147995149887326217162734723764562189454668897290177930876165556737331367971180129291400538165273985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH2)) = N3.frac (638477189722898334755454381289986073403781278528570692607376241258050044403401454084641579640126837409) (1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (638477189722898334755454381289986073403781278528570692607376241258050044403401454084641579640126837409 : Int) * 1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955 = (638477189722898334755454381289986073403781278528570692607376241258050044403401454084641579640126837409 : Int) * 1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH2)) = q11EdgeS005G001082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 1 4 q11EdgeS005G001082F01LogH2 q11EdgeS005G001082F01LogH1 q11EdgeS005G001082F01LogH2_exact hBridge32
theorem q11EdgeS005G001082F01LogH0_exact : hsum (q11EdgeS005G001082F01LogY ^ 2) 0 6 = q11EdgeS005G001082F01LogH0 := by
  have hBridge1 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge8 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F01LogH0 = N3.frac (4046343188359818964155286895672961440726664442757841353523068980480547037188978557744499493453034831624064328067081378058726668) (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865) := by simp only [q11EdgeS005G001082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F01LogH1 = N3.frac (638477189722898334755454381289986073403781278528570692607376241258050044403401454084641579640126837409) (1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955) := by simp only [q11EdgeS005G001082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (104970356482499018144001 : Int) * (638477189722898334755454381289986073403781278528570692607376241258050044403401454084641579640126837409 : Int) * (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 : Int) = (22340392737052265566575570592132889859857697521472963569066868095610335098845291794360180882324109951983104053015356358577803 : Int) * 6365602400856532930967809 * 1896443985449661978651488204171293686568364006691870533792628496670211994103913540387874201614495821955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH1) = N3.frac (22340392737052265566575570592132889859857697521472963569066868095610335098845291794360180882324109951983104053015356358577803) (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 + (22340392737052265566575570592132889859857697521472963569066868095610335098845291794360180882324109951983104053015356358577803 : Int) * 1) * (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 : Int) = (4046343188359818964155286895672961440726664442757841353523068980480547037188978557744499493453034831624064328067081378058726668 : Int) * 1 * 4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH1)) = N3.frac (4046343188359818964155286895672961440726664442757841353523068980480547037188978557744499493453034831624064328067081378058726668) (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4046343188359818964155286895672961440726664442757841353523068980480547037188978557744499493453034831624064328067081378058726668 : Int) * 4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 = (4046343188359818964155286895672961440726664442757841353523068980480547037188978557744499493453034831624064328067081378058726668 : Int) * 4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082F01LogY ^ 2) * q11EdgeS005G001082F01LogH1)) = q11EdgeS005G001082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 0 5 q11EdgeS005G001082F01LogH1 q11EdgeS005G001082F01LogH0 q11EdgeS005G001082F01LogH1_exact hBridge32
theorem q11EdgeS005G001082F01LogP0_exact : (q11EdgeS005G001082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082F01LogP0 := by
  have hBridge1 : q11EdgeS005G001082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082F01LogP1_exact : (q11EdgeS005G001082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082F01LogP1 := by
  have hBridge1 : q11EdgeS005G001082F01LogP1 = N3.frac (104970356482499018144001) (6365602400856532930967809) := by simp only [q11EdgeS005G001082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge10 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (104970356482499018144001 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 1 * 6365602400856532930967809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F01LogP0 * (q11EdgeS005G001082F01LogY ^ 2)) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (104970356482499018144001 : Int) * 6365602400856532930967809 = (104970356482499018144001 : Int) * 6365602400856532930967809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F01LogP0 * (q11EdgeS005G001082F01LogY ^ 2)) = q11EdgeS005G001082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 0 q11EdgeS005G001082F01LogP0 q11EdgeS005G001082F01LogP1 q11EdgeS005G001082F01LogP0_exact hBridge19
theorem q11EdgeS005G001082F01LogP2_exact : (q11EdgeS005G001082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082F01LogP2 := by
  have hBridge1 : q11EdgeS005G001082F01LogP2 = N3.frac (11018775740062923641257790978637006202772288001) (40520893925790456162829087248115505457837394260481) := by simp only [q11EdgeS005G001082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F01LogP1 = N3.frac (104970356482499018144001) (6365602400856532930967809) := by simp only [q11EdgeS005G001082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge10 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge9.trans hBridge8
  have hInt11 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40520893925790456162829087248115505457837394260481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (104970356482499018144001 : Int) * (104970356482499018144001 : Int) * (40520893925790456162829087248115505457837394260481 : Int) = (11018775740062923641257790978637006202772288001 : Int) * 6365602400856532930967809 * 6365602400856532930967809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F01LogP1 * (q11EdgeS005G001082F01LogY ^ 2)) = N3.frac (11018775740062923641257790978637006202772288001) (40520893925790456162829087248115505457837394260481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40520893925790456162829087248115505457837394260481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40520893925790456162829087248115505457837394260481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11018775740062923641257790978637006202772288001 : Int) * 40520893925790456162829087248115505457837394260481 = (11018775740062923641257790978637006202772288001 : Int) * 40520893925790456162829087248115505457837394260481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F01LogP1 * (q11EdgeS005G001082F01LogY ^ 2)) = q11EdgeS005G001082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 1 q11EdgeS005G001082F01LogP1 q11EdgeS005G001082F01LogP2 q11EdgeS005G001082F01LogP1_exact hBridge19
theorem q11EdgeS005G001082F01LogP3_exact : (q11EdgeS005G001082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082F01LogP3 := by
  have hBridge1 : q11EdgeS005G001082F01LogP3 = N3.frac (1156644817435117032752945247261784435185592888411743724301095262432001) (257939899658864629686892616389023347797968282683007952745539124841171856129) := by simp only [q11EdgeS005G001082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F01LogP2 = N3.frac (11018775740062923641257790978637006202772288001) (40520893925790456162829087248115505457837394260481) := by simp only [q11EdgeS005G001082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge10 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge9.trans hBridge8
  have hInt11 : (40520893925790456162829087248115505457837394260481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (257939899658864629686892616389023347797968282683007952745539124841171856129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11018775740062923641257790978637006202772288001 : Int) * (104970356482499018144001 : Int) * (257939899658864629686892616389023347797968282683007952745539124841171856129 : Int) = (1156644817435117032752945247261784435185592888411743724301095262432001 : Int) * 40520893925790456162829087248115505457837394260481 * 6365602400856532930967809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F01LogP2 * (q11EdgeS005G001082F01LogY ^ 2)) = N3.frac (1156644817435117032752945247261784435185592888411743724301095262432001) (257939899658864629686892616389023347797968282683007952745539124841171856129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257939899658864629686892616389023347797968282683007952745539124841171856129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (257939899658864629686892616389023347797968282683007952745539124841171856129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1156644817435117032752945247261784435185592888411743724301095262432001 : Int) * 257939899658864629686892616389023347797968282683007952745539124841171856129 = (1156644817435117032752945247261784435185592888411743724301095262432001 : Int) * 257939899658864629686892616389023347797968282683007952745539124841171856129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F01LogP2 * (q11EdgeS005G001082F01LogY ^ 2)) = q11EdgeS005G001082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 2 q11EdgeS005G001082F01LogP2 q11EdgeS005G001082F01LogP3 q11EdgeS005G001082F01LogP2_exact hBridge19
theorem q11EdgeS005G001082F01LogP4_exact : (q11EdgeS005G001082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082F01LogP4 := by
  have hBridge1 : q11EdgeS005G001082F01LogP4 = N3.frac (121413418809799230583531580027421743601725659023326450178262309054521279253330793160488576001) (1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361) := by simp only [q11EdgeS005G001082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F01LogP3 = N3.frac (1156644817435117032752945247261784435185592888411743724301095262432001) (257939899658864629686892616389023347797968282683007952745539124841171856129) := by simp only [q11EdgeS005G001082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge10 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge9.trans hBridge8
  have hInt11 : (257939899658864629686892616389023347797968282683007952745539124841171856129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1156644817435117032752945247261784435185592888411743724301095262432001 : Int) * (104970356482499018144001 : Int) * (1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361 : Int) = (121413418809799230583531580027421743601725659023326450178262309054521279253330793160488576001 : Int) * 257939899658864629686892616389023347797968282683007952745539124841171856129 * 6365602400856532930967809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F01LogP3 * (q11EdgeS005G001082F01LogY ^ 2)) = N3.frac (121413418809799230583531580027421743601725659023326450178262309054521279253330793160488576001) (1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (121413418809799230583531580027421743601725659023326450178262309054521279253330793160488576001 : Int) * 1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361 = (121413418809799230583531580027421743601725659023326450178262309054521279253330793160488576001 : Int) * 1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F01LogP3 * (q11EdgeS005G001082F01LogY ^ 2)) = q11EdgeS005G001082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 3 q11EdgeS005G001082F01LogP3 q11EdgeS005G001082F01LogP4 q11EdgeS005G001082F01LogP3_exact hBridge19
theorem q11EdgeS005G001082F01LogP5_exact : (q11EdgeS005G001082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082F01LogP5 := by
  have hBridge1 : q11EdgeS005G001082F01LogP5 = N3.frac (12744809854223576888113908948460403526492400057222361863978405972290643310136524009814850619613768222604382450720001) (10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049) := by simp only [q11EdgeS005G001082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F01LogP4 = N3.frac (121413418809799230583531580027421743601725659023326450178262309054521279253330793160488576001) (1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361) := by simp only [q11EdgeS005G001082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge10 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge9.trans hBridge8
  have hInt11 : (1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (121413418809799230583531580027421743601725659023326450178262309054521279253330793160488576001 : Int) * (104970356482499018144001 : Int) * (10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049 : Int) = (12744809854223576888113908948460403526492400057222361863978405972290643310136524009814850619613768222604382450720001 : Int) * 1641942844545161886278344765516271590102479659473480981638639391056460600955769299037120520878351361 * 6365602400856532930967809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F01LogP4 * (q11EdgeS005G001082F01LogY ^ 2)) = N3.frac (12744809854223576888113908948460403526492400057222361863978405972290643310136524009814850619613768222604382450720001) (10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12744809854223576888113908948460403526492400057222361863978405972290643310136524009814850619613768222604382450720001 : Int) * 10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049 = (12744809854223576888113908948460403526492400057222361863978405972290643310136524009814850619613768222604382450720001 : Int) * 10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F01LogP4 * (q11EdgeS005G001082F01LogY ^ 2)) = q11EdgeS005G001082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 4 q11EdgeS005G001082F01LogP4 q11EdgeS005G001082F01LogP5 q11EdgeS005G001082F01LogP4_exact hBridge19
theorem q11EdgeS005G001082F01LogP6_exact : (q11EdgeS005G001082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082F01LogP6 := by
  have hBridge1 : q11EdgeS005G001082F01LogP6 = N3.frac (1337827233699515210633553555651980445318410981204618276314002358874182749344374380057779571599735212545952283773453134082443552745148864001) (66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641) := by simp only [q11EdgeS005G001082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F01LogP5 = N3.frac (12744809854223576888113908948460403526492400057222361863978405972290643310136524009814850619613768222604382450720001) (10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049) := by simp only [q11EdgeS005G001082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge10 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge9.trans hBridge8
  have hInt11 : (10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12744809854223576888113908948460403526492400057222361863978405972290643310136524009814850619613768222604382450720001 : Int) * (104970356482499018144001 : Int) * (66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641 : Int) = (1337827233699515210633553555651980445318410981204618276314002358874182749344374380057779571599735212545952283773453134082443552745148864001 : Int) * 10451955313305887528801847597612541690563134403211346467412992499701134291143203288182180032651196679667743438997574082338049 * 6365602400856532930967809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F01LogP5 * (q11EdgeS005G001082F01LogY ^ 2)) = N3.frac (1337827233699515210633553555651980445318410981204618276314002358874182749344374380057779571599735212545952283773453134082443552745148864001) (66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1337827233699515210633553555651980445318410981204618276314002358874182749344374380057779571599735212545952283773453134082443552745148864001 : Int) * 66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641 = (1337827233699515210633553555651980445318410981204618276314002358874182749344374380057779571599735212545952283773453134082443552745148864001 : Int) * 66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F01LogP5 * (q11EdgeS005G001082F01LogY ^ 2)) = q11EdgeS005G001082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01LogY ^ 2) 5 q11EdgeS005G001082F01LogP5 q11EdgeS005G001082F01LogP6 q11EdgeS005G001082F01LogP5_exact hBridge19
def q11EdgeS005G001082F01LogPositive : QI := ⟨((1285162029327 : Rat) / 549755813888), ((642581014667 : Rat) / 274877906944)⟩
theorem q11EdgeS005G001082F01LogPositive_exact : logPos q11EdgeS005G001082F01LogArgument q11EdgeS005G001082F01LogK = q11EdgeS005G001082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082F01LogArgument q11EdgeS005G001082F01LogK q11EdgeS005G001082F01LogDown q11EdgeS005G001082F01LogUp q11EdgeS005G001082F01LogY q11EdgeS005G001082F01LogH0 q11EdgeS005G001082F01LogP6 q11EdgeS005G001082F01LogPositive
    q11EdgeS005G001082F01LogDown_exact q11EdgeS005G001082F01LogUp_exact q11EdgeS005G001082F01LogY_exact q11EdgeS005G001082F01LogH0_exact q11EdgeS005G001082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F01LogDown = N3.frac (1423502918527) (1099511627776) := by simp only [q11EdgeS005G001082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082F01LogUp = N3.frac (11121116551) (8589934592) := by simp only [q11EdgeS005G001082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082F01LogY = N3.frac (323991290751) (2523014546303) := by simp only [q11EdgeS005G001082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082F01LogH0 = N3.frac (4046343188359818964155286895672961440726664442757841353523068980480547037188978557744499493453034831624064328067081378058726668) (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865) := by simp only [q11EdgeS005G001082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082F01LogP6 = N3.frac (1337827233699515210633553555651980445318410981204618276314002358874182749344374380057779571599735212545952283773453134082443552745148864001) (66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641) := by simp only [q11EdgeS005G001082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1423502918527 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2523014546303 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2523014546303 ≤ (323991290751 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G001082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (323991290751 : Int) * (4046343188359818964155286895672961440726664442757841353523068980480547037188978557744499493453034831624064328067081378058726668 : Int) * (10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095 : Int) = (1310979952418214464821359203729798653951684592191969174254424020240702058825425961634902778154314429096042555243109212590602663844825447668 : Int) * 2523014546303 * 4024002795622766698588711325080828550866806745236368389954002112384936702090133265950139312570710721672081224014066021700148865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0) = N3.frac (1310979952418214464821359203729798653951684592191969174254424020240702058825425961634902778154314429096042555243109212590602663844825447668) (10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1310979952418214464821359203729798653951684592191969174254424020240702058825425961634902778154314429096042555243109212590602663844825447668 : Int) * (10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095 : Int) = (2621959904836428929642718407459597307903369184383938348508848040481404117650851923269805556308628858192085110486218425181205327689650895336 : Int) * 1 * 10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0)) = N3.frac (2621959904836428929642718407459597307903369184383938348508848040481404117650851923269805556308628858192085110486218425181205327689650895336) (10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (167863706211350205644647836601375257180329073093732397859256041033479279172762778251918231602818787188314551836594467061312282291076859622268561850658867751972223 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (323991290751 : Int) * (1337827233699515210633553555651980445318410981204618276314002358874182749344374380057779571599735212545952283773453134082443552745148864001 : Int) * (167863706211350205644647836601375257180329073093732397859256041033479279172762778251918231602818787188314551836594467061312282291076859622268561850658867751972223 : Int) = (433444372248145657976122656965570655828123748984776676185218394826505188170341754395495437361638033442588409320217313779777156701998929801325348154751 : Int) * 2523014546303 * 66532991836025153506321566442906993271107464369167706001564299389895509725541011131799992892265865415251551473129416894354309827307473535507074864641 := by decide +kernel
  have hBridge31 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) = N3.frac (433444372248145657976122656965570655828123748984776676185218394826505188170341754395495437361638033442588409320217313779777156701998929801325348154751) (167863706211350205644647836601375257180329073093732397859256041033479279172762778251918231602818787188314551836594467061312282291076859622268561850658867751972223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2523014546303 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (323991290751 : Int) * (323991290751 : Int) * (6365602400856532930967809 : Int) = (104970356482499018144001 : Int) * 2523014546303 * 2523014546303 := by decide +kernel
  have hBridge36 : (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) = N3.frac (104970356482499018144001) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G001082F01LogY ^ 2) = (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogY) := pow_two q11EdgeS005G001082F01LogY
  have hBridge38 : (q11EdgeS005G001082F01LogY ^ 2) = N3.frac (104970356482499018144001) (6365602400856532930967809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6365602400856532930967809 - (104970356482499018144001 : Int) * 1) * (6365602400856532930967809 : Int) = (6260632044374033912823808 : Int) * 1 * 6365602400856532930967809 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2)) = N3.frac (6260632044374033912823808) (6365602400856532930967809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (167863706211350205644647836601375257180329073093732397859256041033479279172762778251918231602818787188314551836594467061312282291076859622268561850658867751972223 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6365602400856532930967809 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (165095592218068448844338916893317867003869680206185937100013507101021552300596479520453862810046432683628073343725354194708745556553979948839265544732537966821376 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6260632044374033912823808 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (433444372248145657976122656965570655828123748984776676185218394826505188170341754395495437361638033442588409320217313779777156701998929801325348154751 : Int) * 6365602400856532930967809 * (165095592218068448844338916893317867003869680206185937100013507101021552300596479520453862810046432683628073343725354194708745556553979948839265544732537966821376 : Int) = (433444372248145657976122656965570655828123748984776676185218394826505188170341754395495437361638033442588409320217313779777156701998929801325348154751 : Int) * 167863706211350205644647836601375257180329073093732397859256041033479279172762778251918231602818787188314551836594467061312282291076859622268561850658867751972223 * (6260632044374033912823808 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2))) = N3.frac (433444372248145657976122656965570655828123748984776676185218394826505188170341754395495437361638033442588409320217313779777156701998929801325348154751) (165095592218068448844338916893317867003869680206185937100013507101021552300596479520453862810046432683628073343725354194708745556553979948839265544732537966821376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (165095592218068448844338916893317867003869680206185937100013507101021552300596479520453862810046432683628073343725354194708745556553979948839265544732537966821376 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (82547796109034224422169458446658933501934840103092968550006753550510776150298239760226931405023216341814036671862677097354372778276989974419632772366268983410688 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (433444372248145657976122656965570655828123748984776676185218394826505188170341754395495437361638033442588409320217313779777156701998929801325348154751 : Int) * (82547796109034224422169458446658933501934840103092968550006753550510776150298239760226931405023216341814036671862677097354372778276989974419632772366268983410688 : Int) = (433444372248145657976122656965570655828123748984776676185218394826505188170341754395495437361638033442588409320217313779777156701998929801325348154751 : Int) * 1 * 165095592218068448844338916893317867003869680206185937100013507101021552300596479520453862810046432683628073343725354194708745556553979948839265544732537966821376 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2)))) = N3.frac (433444372248145657976122656965570655828123748984776676185218394826505188170341754395495437361638033442588409320217313779777156701998929801325348154751) (82547796109034224422169458446658933501934840103092968550006753550510776150298239760226931405023216341814036671862677097354372778276989974419632772366268983410688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G001082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G001082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G001082F01LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G001082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((11121116551 : Int) * 1099511627776 - (1423502918527 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G001082F01LogUp - q11EdgeS005G001082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1423502918527 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1423502918527 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1423502918527 : Int) = (1 : Int) * 1099511627776 * (1423502918527 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G001082F01LogUp - q11EdgeS005G001082F01LogDown) / q11EdgeS005G001082F01LogDown) = N3.frac (1) (1423502918527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (82547796109034224422169458446658933501934840103092968550006753550510776150298239760226931405023216341814036671862677097354372778276989974419632772366268983410688 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2621959904836428929642718407459597307903369184383938348508848040481404117650851923269805556308628858192085110486218425181205327689650895336 : Int) * 82547796109034224422169458446658933501934840103092968550006753550510776150298239760226931405023216341814036671862677097354372778276989974419632772366268983410688 - (433444372248145657976122656965570655828123748984776676185218394826505188170341754395495437361638033442588409320217313779777156701998929801325348154751 : Int) * 10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095) * (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 : Int) = (8207563099474543645645930477158158333630054947580407584960644075305208461632615795870785865468779460721271685525842090808860499911678318927996507863581020568900609 : Int) * 10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095 * 82547796109034224422169458446658933501934840103092968550006753550510776150298239760226931405023216341814036671862677097354372778276989974419632772366268983410688 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2))))) = N3.frac (8207563099474543645645930477158158333630054947580407584960644075305208461632615795870785865468779460721271685525842090808860499911678318927996507863581020568900609) (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G001082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((8207563099474543645645930477158158333630054947580407584960644075305208461632615795870785865468779460721271685525842090808860499911678318927996507863581020568900609 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880) * (3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000 : Int) = (7085236541244798279357393554703756034678436724412452588826165442011675792406702650069830614072919930470153841083118568588325945499557269321830034107905030028468400428311713278513 : Int) * 31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2))))) + ((q11EdgeS005G001082F01LogK : Rat) * L2.lo)) = N3.frac (7085236541244798279357393554703756034678436724412452588826165442011675792406702650069830614072919930470153841083118568588325945499557269321830034107905030028468400428311713278513) (3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (82547796109034224422169458446658933501934840103092968550006753550510776150298239760226931405023216341814036671862677097354372778276989974419632772366268983410688 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2621959904836428929642718407459597307903369184383938348508848040481404117650851923269805556308628858192085110486218425181205327689650895336 : Int) * 82547796109034224422169458446658933501934840103092968550006753550510776150298239760226931405023216341814036671862677097354372778276989974419632772366268983410688 + (433444372248145657976122656965570655828123748984776676185218394826505188170341754395495437361638033442588409320217313779777156701998929801325348154751 : Int) * 10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095) * (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 : Int) = (8207563099808295812277002633799772779493544352568062871678922115967826625649024790761949016353310947489732971276635165985427831522106729588535683810601538648058879 : Int) * 10152617587720178356377414654246244591068545377714916099875167222617984690715310653803998375925236016045743718947613692230089241335535396095 * 82547796109034224422169458446658933501934840103092968550006753550510776150298239760226931405023216341814036671862677097354372778276989974419632772366268983410688 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2))))) = N3.frac (8207563099808295812277002633799772779493544352568062871678922115967826625649024790761949016353310947489732971276635165985427831522106729588535683810601538648058879) (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1423502918527 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((8207563099808295812277002633799772779493544352568062871678922115967826625649024790761949016353310947489732971276635165985427831522106729588535683810601538648058879 : Int) * 1423502918527 + (1 : Int) * 31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880) * (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 : Int) = (8207563099830621654457125553346615930327729961809384495277809812280324654655706593384951094614850045611274604520794039848021068690936191399068842665707295375928319 : Int) * 31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 * 1423502918527 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2))))) + ((q11EdgeS005G001082F01LogUp - q11EdgeS005G001082F01LogDown) / q11EdgeS005G001082F01LogDown)) = N3.frac (8207563099830621654457125553346615930327729961809384495277809812280324654655706593384951094614850045611274604520794039848021068690936191399068842665707295375928319) (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G001082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((8207563099830621654457125553346615930327729961809384495277809812280324654655706593384951094614850045611274604520794039848021068690936191399068842665707295375928319 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880) * (3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000 : Int) = (7085236541278756524530517656408772373589996853457449611313033392193082630985723016534922812978832811540583168548915398185222668401403131187685883885225529279593963654256522302927 : Int) * 31780901501978176402535241501963689398244913439690792891752600116946648817864822307687368590933938291598404118667130682481433519636641140151558617361013558613114880 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2))))) + ((q11EdgeS005G001082F01LogUp - q11EdgeS005G001082F01LogDown) / q11EdgeS005G001082F01LogDown)) + ((q11EdgeS005G001082F01LogK : Rat) * L2.hi)) = N3.frac (7085236541278756524530517656408772373589996853457449611313033392193082630985723016534922812978832811540583168548915398185222668401403131187685883885225529279593963654256522302927) (3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2570324058654 : Int) * 3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000 ≤ (7085236541244798279357393554703756034678436724412452588826165442011675792406702650069830614072919930470153841083118568588325945499557269321830034107905030028468400428311713278513 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (7085236541244798279357393554703756034678436724412452588826165442011675792406702650069830614072919930470153841083118568588325945499557269321830034107905030028468400428311713278513 : Int) * 1099511627776 < ((2570324058654 : Int)+1) * 3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2))))) + ((q11EdgeS005G001082F01LogK : Rat) * L2.lo))) = N3.frac (2570324058654) 1099511627776 := root129_rdn_cert (2570324058654 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2570324058668 : Int)-1) * 3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000 < (7085236541278756524530517656408772373589996853457449611313033392193082630985723016534922812978832811540583168548915398185222668401403131187685883885225529279593963654256522302927 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (7085236541278756524530517656408772373589996853457449611313033392193082630985723016534922812978832811540583168548915398185222668401403131187685883885225529279593963654256522302927 : Int) * 1099511627776 ≤ (2570324058668 : Int) * 3030862951467340126279377126880997600388041824311332024741420757002510911737901907700287684529680089149322902552331035850661613429702867522388326393224101888000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2))))) + ((q11EdgeS005G001082F01LogUp - q11EdgeS005G001082F01LogDown) / q11EdgeS005G001082F01LogDown)) + ((q11EdgeS005G001082F01LogK : Rat) * L2.hi))) = N3.frac (2570324058668) 1099511627776 := root129_rup_cert (2570324058668 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G001082F01LogPositive.lo = N3.frac (1285162029327) (549755813888) := by simp only [q11EdgeS005G001082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G001082F01LogPositive.hi = N3.frac (642581014667) (274877906944) := by simp only [q11EdgeS005G001082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2570324058654 : Int) * 549755813888 = (1285162029327 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2))))) + ((q11EdgeS005G001082F01LogK : Rat) * L2.lo))) = q11EdgeS005G001082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2570324058668 : Int) * 274877906944 = (642581014667 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F01LogY * q11EdgeS005G001082F01LogP6) / ((1 : Rat) - (q11EdgeS005G001082F01LogY ^ 2))))) + ((q11EdgeS005G001082F01LogUp - q11EdgeS005G001082F01LogDown) / q11EdgeS005G001082F01LogDown)) + ((q11EdgeS005G001082F01LogK : Rat) * L2.hi))) = q11EdgeS005G001082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G001082F01LogValue : QI := ⟨((1285162029327 : Rat) / 549755813888), ((642581014667 : Rat) / 274877906944)⟩
theorem q11EdgeS005G001082F01LogValue_exact : logI q11EdgeS005G001082F01LogArgument = q11EdgeS005G001082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082F01LogArgument q11EdgeS005G001082F01LogK q11EdgeS005G001082F01LogPositive q11EdgeS005G001082F01LogValue q11EdgeS005G001082F01LogK_exact q11EdgeS005G001082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F01LogArgument = N3.frac (600161587340580289639130834205112294081913081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (600161587340580289639130834205112294081913081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082F01LogPositive.lo = N3.frac (1285162029327) (549755813888) := by simp only [q11EdgeS005G001082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082F01LogPositive.hi = N3.frac (642581014667) (274877906944) := by simp only [q11EdgeS005G001082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082F01LogValue.lo = N3.frac (1285162029327) (549755813888) := by simp only [q11EdgeS005G001082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082F01LogValue.hi = N3.frac (642581014667) (274877906944) := by simp only [q11EdgeS005G001082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1285162029327 : Int) * 549755813888 = (1285162029327 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082F01LogPositive.lo = q11EdgeS005G001082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (642581014667 : Int) * 274877906944 = (642581014667 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082F01LogPositive.hi = q11EdgeS005G001082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082F01AtanMagnitude : Rat := ((23057939192167029202741 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082F01AtanReduced : Rat := ((8276051446850000000000 : Rat) / 23057939192167029202741)
def q11EdgeS005G001082F01AtanRatio : Rat := ((10046266595232970797259 : Rat) / 100507808215518116810964)
def q11EdgeS005G001082F01AtanDown : Rat := ((27475444777 : Rat) / 274877906944)
def q11EdgeS005G001082F01AtanUp : Rat := ((109901779109 : Rat) / 1099511627776)
def q11EdgeS005G001082F01AtanIndex : Nat := 1
theorem q11EdgeS005G001082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082F01AtanArgument = q11EdgeS005G001082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082F01AtanArgument = N3.frac (23057939192167029202741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (23057939192167029202741 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082F01AtanMagnitude = N3.frac (23057939192167029202741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23057939192167029202741 : Int) * 8276051446850000000000 = (23057939192167029202741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082F01AtanArgument = q11EdgeS005G001082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082F01AtanMagnitude = q11EdgeS005G001082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G001082F01AtanMagnitude = N3.frac (23057939192167029202741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8276051446850000000000 < (23057939192167029202741 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23057939192167029202741 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23057939192167029202741 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8276051446850000000000 * (23057939192167029202741 : Int) = (8276051446850000000000 : Int) * 1 * (23057939192167029202741 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G001082F01AtanMagnitude) = N3.frac (8276051446850000000000) (23057939192167029202741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G001082F01AtanReduced = N3.frac (8276051446850000000000) (23057939192167029202741) := by simp only [q11EdgeS005G001082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (23057939192167029202741 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (23057939192167029202741 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8276051446850000000000 : Int) * 23057939192167029202741 = (8276051446850000000000 : Int) * 23057939192167029202741 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G001082F01AtanMagnitude) = q11EdgeS005G001082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G001082F01AtanIndex_exact : atIdx q11EdgeS005G001082F01AtanReduced = q11EdgeS005G001082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G001082F01AtanReduced = N3.frac (8276051446850000000000) (23057939192167029202741) := by simp only [q11EdgeS005G001082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (23057939192167029202741 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 23057939192167029202741 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (23057939192167029202741 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8276051446850000000000 : Int) * 8 < (3 : Int) * 23057939192167029202741 := by decide +kernel
  have hBridge25 : q11EdgeS005G001082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G001082F01AtanIndex]
theorem q11EdgeS005G001082F01AtanRatio_exact : (q11EdgeS005G001082F01AtanReduced - (q11EdgeS005G001082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082F01AtanReduced * ((q11EdgeS005G001082F01AtanIndex : Rat) / 4)) = q11EdgeS005G001082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G001082F01AtanReduced = N3.frac (8276051446850000000000) (23057939192167029202741) := by simp only [q11EdgeS005G001082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G001082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G001082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23057939192167029202741 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (92231756768668116810964 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8276051446850000000000 : Int) * 4 - (1 : Int) * 23057939192167029202741) * (92231756768668116810964 : Int) = (10046266595232970797259 : Int) * 23057939192167029202741 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082F01AtanReduced - ((q11EdgeS005G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (10046266595232970797259) (92231756768668116810964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23057939192167029202741 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23057939192167029202741 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8276051446850000000000 : Int) * (1 : Int) * (23057939192167029202741 : Int) = (2069012861712500000000 : Int) * 23057939192167029202741 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F01AtanReduced * ((q11EdgeS005G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2069012861712500000000) (23057939192167029202741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (23057939192167029202741 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23057939192167029202741 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 23057939192167029202741 + (2069012861712500000000 : Int) * 1) * (23057939192167029202741 : Int) = (25126952053879529202741 : Int) * 1 * 23057939192167029202741 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082F01AtanReduced * ((q11EdgeS005G001082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (25126952053879529202741) (23057939192167029202741) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (92231756768668116810964 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (23057939192167029202741 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (100507808215518116810964 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25126952053879529202741 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (10046266595232970797259 : Int) * 23057939192167029202741 * (100507808215518116810964 : Int) = (10046266595232970797259 : Int) * 92231756768668116810964 * (25126952053879529202741 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082F01AtanReduced - ((q11EdgeS005G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082F01AtanReduced * ((q11EdgeS005G001082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10046266595232970797259) (100507808215518116810964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082F01AtanRatio = N3.frac (10046266595232970797259) (100507808215518116810964) := by simp only [q11EdgeS005G001082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (100507808215518116810964 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100507808215518116810964 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (10046266595232970797259 : Int) * 100507808215518116810964 = (10046266595232970797259 : Int) * 100507808215518116810964 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082F01AtanReduced - ((q11EdgeS005G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082F01AtanReduced * ((q11EdgeS005G001082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082F01AtanDown_exact : rdn q11EdgeS005G001082F01AtanRatio = q11EdgeS005G001082F01AtanDown := by
  have hBridge1 : q11EdgeS005G001082F01AtanRatio = N3.frac (10046266595232970797259) (100507808215518116810964) := by simp only [q11EdgeS005G001082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (100507808215518116810964 : Nat) := by decide +kernel
  have hInt3 : (109901779108 : Int) * 100507808215518116810964 ≤ (10046266595232970797259 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (10046266595232970797259 : Int) * 1099511627776 < ((109901779108 : Int)+1) * 100507808215518116810964 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082F01AtanRatio) = N3.frac (109901779108) 1099511627776 := root129_rdn_cert (109901779108 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (109901779108 : Int) * 274877906944 = (27475444777 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082F01AtanRatio) = q11EdgeS005G001082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082F01AtanUp_exact : rup q11EdgeS005G001082F01AtanRatio = q11EdgeS005G001082F01AtanUp := by
  have hBridge1 : q11EdgeS005G001082F01AtanRatio = N3.frac (10046266595232970797259) (100507808215518116810964) := by simp only [q11EdgeS005G001082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (100507808215518116810964 : Nat) := by decide +kernel
  have hInt3 : ((109901779109 : Int)-1) * 100507808215518116810964 < (10046266595232970797259 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (10046266595232970797259 : Int) * 1099511627776 ≤ (109901779109 : Int) * 100507808215518116810964 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082F01AtanRatio) = N3.frac (109901779109) 1099511627776 := root129_rup_cert (109901779109 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082F01AtanUp = N3.frac (109901779109) (1099511627776) := by simp only [q11EdgeS005G001082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (109901779109 : Int) * 1099511627776 = (109901779109 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082F01AtanRatio) = q11EdgeS005G001082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082F01AtanH0 : Rat := ((773158939574120887988891789912903350534163965353266591206966416666804507100208197194562053001250451955128995042031263 : Rat) / (315 * 2 ^ 380))
def q11EdgeS005G001082F01AtanH1 : Rat := ((3401850833109435083890577104661273764440085329566423108611328125728248409444906855520873551313 : Rat) / (315 * 2 ^ 304))
def q11EdgeS005G001082F01AtanH2 : Rat := ((26983183679783950634731781939008053338895006253890092714557015760735423 : Rat) / (315 * 2 ^ 228))
def q11EdgeS005G001082F01AtanH3 : Rat := ((50984910307825343723211078489719103821815723709 : Rat) / (63 * 2 ^ 152))
def q11EdgeS005G001082F01AtanH4 : Rat := ((74940218217619251672085 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G001082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082F01AtanP1 : Rat := ((754900065693976579729 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G001082F01AtanP2 : Rat := ((569874109184770155773403057982361093713441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G001082F01AtanP3 : Rat := ((430198002460879372771559590942703955423296125700758428815437489 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G001082F01AtanP4 : Rat := ((324756500319135336816458557595674363392327365597409434183420821220142010611024060481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G001082F01AtanP5 : Rat := ((245158703425461191842774896213329141878420397183019936635056739778886100666931290061174534179730014589649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G001082F01AtanP6 : Rat := ((185070321321330774871086073141283260265002891352096332652362096198984184570663930088009072319526424102740820512752882466625121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G001082F01AtanH6_exact : hsum (-q11EdgeS005G001082F01AtanDown ^ 2) 6 0 = q11EdgeS005G001082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge8 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (-754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082F01AtanH5_exact : hsum (-q11EdgeS005G001082F01AtanDown ^ 2) 5 1 = q11EdgeS005G001082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge8 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (-754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-754900065693976579729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH6)) = q11EdgeS005G001082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F01AtanDown ^ 2) 5 0 q11EdgeS005G001082F01AtanH6 q11EdgeS005G001082F01AtanH5 q11EdgeS005G001082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b9252e2dfd5e958e : q11EdgeS005G001082F01AtanH4 = N3.frac (74940218217619251672085) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanH4_exact : hsum (-q11EdgeS005G001082F01AtanDown ^ 2) 4 2 = q11EdgeS005G001082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge8 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (-754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F01AtanH4 = N3.frac (74940218217619251672085) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b9252e2dfd5e958e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-754900065693976579729 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-68627278699452416339 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH5) = N3.frac (-68627278699452416339) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-68627278699452416339 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (74940218217619251672085 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH5)) = N3.frac (74940218217619251672085) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (74940218217619251672085 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (74940218217619251672085 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH5)) = q11EdgeS005G001082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F01AtanDown ^ 2) 4 1 q11EdgeS005G001082F01AtanH5 q11EdgeS005G001082F01AtanH4 q11EdgeS005G001082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4150793bc5a8a4e4 : q11EdgeS005G001082F01AtanH3 = N3.frac (50984910307825343723211078489719103821815723709) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanH3_exact : hsum (-q11EdgeS005G001082F01AtanDown ^ 2) 3 3 = q11EdgeS005G001082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge8 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (-754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F01AtanH3 = N3.frac (50984910307825343723211078489719103821815723709) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4150793bc5a8a4e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F01AtanH4 = N3.frac (74940218217619251672085) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b9252e2dfd5e958e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-754900065693976579729 : Int) * (74940218217619251672085 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-56572375655601713555316630066103012566164965 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH4) = N3.frac (-56572375655601713555316630066103012566164965) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-56572375655601713555316630066103012566164965 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (50984910307825343723211078489719103821815723709 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH4)) = N3.frac (50984910307825343723211078489719103821815723709) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (50984910307825343723211078489719103821815723709 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (50984910307825343723211078489719103821815723709 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH4)) = q11EdgeS005G001082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F01AtanDown ^ 2) 3 2 q11EdgeS005G001082F01AtanH4 q11EdgeS005G001082F01AtanH3 q11EdgeS005G001082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_577b429a3fce01df : q11EdgeS005G001082F01AtanH2 = N3.frac (26983183679783950634731781939008053338895006253890092714557015760735423) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanH2_exact : hsum (-q11EdgeS005G001082F01AtanDown ^ 2) 2 4 = q11EdgeS005G001082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge8 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (-754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F01AtanH2 = N3.frac (26983183679783950634731781939008053338895006253890092714557015760735423) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_577b429a3fce01df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F01AtanH3 = N3.frac (50984910307825343723211078489719103821815723709) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4150793bc5a8a4e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-754900065693976579729 : Int) * (50984910307825343723211078489719103821815723709 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-38488512140778855658513853741546876026247064806160869279084674094861 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH3) = N3.frac (-38488512140778855658513853741546876026247064806160869279084674094861) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-38488512140778855658513853741546876026247064806160869279084674094861 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (26983183679783950634731781939008053338895006253890092714557015760735423 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH3)) = N3.frac (26983183679783950634731781939008053338895006253890092714557015760735423) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (26983183679783950634731781939008053338895006253890092714557015760735423 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (26983183679783950634731781939008053338895006253890092714557015760735423 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH3)) = q11EdgeS005G001082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F01AtanDown ^ 2) 2 3 q11EdgeS005G001082F01AtanH3 q11EdgeS005G001082F01AtanH2 q11EdgeS005G001082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_456c14fd02aee907 : q11EdgeS005G001082F01AtanH1 = N3.frac (3401850833109435083890577104661273764440085329566423108611328125728248409444906855520873551313) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanH1_exact : hsum (-q11EdgeS005G001082F01AtanDown ^ 2) 1 5 = q11EdgeS005G001082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge8 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (-754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F01AtanH1 = N3.frac (3401850833109435083890577104661273764440085329566423108611328125728248409444906855520873551313) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_456c14fd02aee907
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F01AtanH2 = N3.frac (26983183679783950634731781939008053338895006253890092714557015760735423) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_577b429a3fce01df
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-754900065693976579729 : Int) * (26983183679783950634731781939008053338895006253890092714557015760735423 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-20369607132501541040411651866481546126381571792349792457387829187112174157498810867234040367 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH2) = N3.frac (-20369607132501541040411651866481546126381571792349792457387829187112174157498810867234040367) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-20369607132501541040411651866481546126381571792349792457387829187112174157498810867234040367 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3401850833109435083890577104661273764440085329566423108611328125728248409444906855520873551313 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH2)) = N3.frac (3401850833109435083890577104661273764440085329566423108611328125728248409444906855520873551313) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3401850833109435083890577104661273764440085329566423108611328125728248409444906855520873551313 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3401850833109435083890577104661273764440085329566423108611328125728248409444906855520873551313 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH2)) = q11EdgeS005G001082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F01AtanDown ^ 2) 1 4 q11EdgeS005G001082F01AtanH2 q11EdgeS005G001082F01AtanH1 q11EdgeS005G001082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2032801af664442 : q11EdgeS005G001082F01AtanH0 = N3.frac (773158939574120887988891789912903350534163965353266591206966416666804507100208197194562053001250451955128995042031263) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanH0_exact : hsum (-q11EdgeS005G001082F01AtanDown ^ 2) 0 6 = q11EdgeS005G001082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge8 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (-754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F01AtanH0 = N3.frac (773158939574120887988891789912903350534163965353266591206966416666804507100208197194562053001250451955128995042031263) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f2032801af664442
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F01AtanH1 = N3.frac (3401850833109435083890577104661273764440085329566423108611328125728248409444906855520873551313) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_456c14fd02aee907
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-754900065693976579729 : Int) * (3401850833109435083890577104661273764440085329566423108611328125728248409444906855520873551313 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-2568057417395421502851812058674046253343401534021890068265609729283140276143136717656313891796324723251493517134177 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH1) = N3.frac (-2568057417395421502851812058674046253343401534021890068265609729283140276143136717656313891796324723251493517134177) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-2568057417395421502851812058674046253343401534021890068265609729283140276143136717656313891796324723251493517134177 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (773158939574120887988891789912903350534163965353266591206966416666804507100208197194562053001250451955128995042031263 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH1)) = N3.frac (773158939574120887988891789912903350534163965353266591206966416666804507100208197194562053001250451955128995042031263) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (773158939574120887988891789912903350534163965353266591206966416666804507100208197194562053001250451955128995042031263 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (773158939574120887988891789912903350534163965353266591206966416666804507100208197194562053001250451955128995042031263 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082F01AtanDown ^ 2)) * q11EdgeS005G001082F01AtanH1)) = q11EdgeS005G001082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F01AtanDown ^ 2) 0 5 q11EdgeS005G001082F01AtanH1 q11EdgeS005G001082F01AtanH0 q11EdgeS005G001082F01AtanH1_exact hBridge33
theorem q11EdgeS005G001082F01AtanP0_exact : (q11EdgeS005G001082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G001082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_418203a5aadf964f : q11EdgeS005G001082F01AtanP1 = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanP1_exact : (q11EdgeS005G001082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G001082F01AtanP1 = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_418203a5aadf964f
  have hBridge2 : q11EdgeS005G001082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge10 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (754900065693976579729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F01AtanP0 * (q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (754900065693976579729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (754900065693976579729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F01AtanP0 * (q11EdgeS005G001082F01AtanDown ^ 2)) = q11EdgeS005G001082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01AtanDown ^ 2) 0 q11EdgeS005G001082F01AtanP0 q11EdgeS005G001082F01AtanP1 q11EdgeS005G001082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8014bb987f0ee7cc : q11EdgeS005G001082F01AtanP2 = N3.frac (569874109184770155773403057982361093713441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanP2_exact : (q11EdgeS005G001082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G001082F01AtanP2 = N3.frac (569874109184770155773403057982361093713441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8014bb987f0ee7cc
  have hBridge2 : q11EdgeS005G001082F01AtanP1 = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_418203a5aadf964f
  have hBridge3 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge10 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (754900065693976579729 : Int) * (754900065693976579729 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (569874109184770155773403057982361093713441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F01AtanP1 * (q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (569874109184770155773403057982361093713441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (569874109184770155773403057982361093713441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (569874109184770155773403057982361093713441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F01AtanP1 * (q11EdgeS005G001082F01AtanDown ^ 2)) = q11EdgeS005G001082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01AtanDown ^ 2) 1 q11EdgeS005G001082F01AtanP1 q11EdgeS005G001082F01AtanP2 q11EdgeS005G001082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_35da418c73478911 : q11EdgeS005G001082F01AtanP3 = N3.frac (430198002460879372771559590942703955423296125700758428815437489) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanP3_exact : (q11EdgeS005G001082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G001082F01AtanP3 = N3.frac (430198002460879372771559590942703955423296125700758428815437489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_35da418c73478911
  have hBridge2 : q11EdgeS005G001082F01AtanP2 = N3.frac (569874109184770155773403057982361093713441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8014bb987f0ee7cc
  have hBridge3 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge10 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (569874109184770155773403057982361093713441 : Int) * (754900065693976579729 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (430198002460879372771559590942703955423296125700758428815437489 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F01AtanP2 * (q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (430198002460879372771559590942703955423296125700758428815437489) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (430198002460879372771559590942703955423296125700758428815437489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (430198002460879372771559590942703955423296125700758428815437489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F01AtanP2 * (q11EdgeS005G001082F01AtanDown ^ 2)) = q11EdgeS005G001082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01AtanDown ^ 2) 2 q11EdgeS005G001082F01AtanP2 q11EdgeS005G001082F01AtanP3 q11EdgeS005G001082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2b6c605bf479f307 : q11EdgeS005G001082F01AtanP4 = N3.frac (324756500319135336816458557595674363392327365597409434183420821220142010611024060481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanP4_exact : (q11EdgeS005G001082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G001082F01AtanP4 = N3.frac (324756500319135336816458557595674363392327365597409434183420821220142010611024060481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2b6c605bf479f307
  have hBridge2 : q11EdgeS005G001082F01AtanP3 = N3.frac (430198002460879372771559590942703955423296125700758428815437489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_35da418c73478911
  have hBridge3 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge10 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (430198002460879372771559590942703955423296125700758428815437489 : Int) * (754900065693976579729 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (324756500319135336816458557595674363392327365597409434183420821220142010611024060481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F01AtanP3 * (q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (324756500319135336816458557595674363392327365597409434183420821220142010611024060481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324756500319135336816458557595674363392327365597409434183420821220142010611024060481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (324756500319135336816458557595674363392327365597409434183420821220142010611024060481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F01AtanP3 * (q11EdgeS005G001082F01AtanDown ^ 2)) = q11EdgeS005G001082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01AtanDown ^ 2) 3 q11EdgeS005G001082F01AtanP3 q11EdgeS005G001082F01AtanP4 q11EdgeS005G001082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6afbe8f1b666fa0a : q11EdgeS005G001082F01AtanP5 = N3.frac (245158703425461191842774896213329141878420397183019936635056739778886100666931290061174534179730014589649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanP5_exact : (q11EdgeS005G001082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G001082F01AtanP5 = N3.frac (245158703425461191842774896213329141878420397183019936635056739778886100666931290061174534179730014589649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6afbe8f1b666fa0a
  have hBridge2 : q11EdgeS005G001082F01AtanP4 = N3.frac (324756500319135336816458557595674363392327365597409434183420821220142010611024060481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2b6c605bf479f307
  have hBridge3 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge10 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324756500319135336816458557595674363392327365597409434183420821220142010611024060481 : Int) * (754900065693976579729 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (245158703425461191842774896213329141878420397183019936635056739778886100666931290061174534179730014589649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F01AtanP4 * (q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (245158703425461191842774896213329141878420397183019936635056739778886100666931290061174534179730014589649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (245158703425461191842774896213329141878420397183019936635056739778886100666931290061174534179730014589649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (245158703425461191842774896213329141878420397183019936635056739778886100666931290061174534179730014589649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F01AtanP4 * (q11EdgeS005G001082F01AtanDown ^ 2)) = q11EdgeS005G001082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01AtanDown ^ 2) 4 q11EdgeS005G001082F01AtanP4 q11EdgeS005G001082F01AtanP5 q11EdgeS005G001082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65924ed33792748d : q11EdgeS005G001082F01AtanP6 = N3.frac (185070321321330774871086073141283260265002891352096332652362096198984184570663930088009072319526424102740820512752882466625121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanP6_exact : (q11EdgeS005G001082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G001082F01AtanP6 = N3.frac (185070321321330774871086073141283260265002891352096332652362096198984184570663930088009072319526424102740820512752882466625121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_65924ed33792748d
  have hBridge2 : q11EdgeS005G001082F01AtanP5 = N3.frac (245158703425461191842774896213329141878420397183019936635056739778886100666931290061174534179730014589649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6afbe8f1b666fa0a
  have hBridge3 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27475444777 : Int) * (27475444777 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (754900065693976579729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F01AtanDown ^ 2) = (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanDown) := pow_two q11EdgeS005G001082F01AtanDown
  have hBridge10 : (q11EdgeS005G001082F01AtanDown ^ 2) = N3.frac (754900065693976579729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (245158703425461191842774896213329141878420397183019936635056739778886100666931290061174534179730014589649 : Int) * (754900065693976579729 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (185070321321330774871086073141283260265002891352096332652362096198984184570663930088009072319526424102740820512752882466625121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F01AtanP5 * (q11EdgeS005G001082F01AtanDown ^ 2)) = N3.frac (185070321321330774871086073141283260265002891352096332652362096198984184570663930088009072319526424102740820512752882466625121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185070321321330774871086073141283260265002891352096332652362096198984184570663930088009072319526424102740820512752882466625121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (185070321321330774871086073141283260265002891352096332652362096198984184570663930088009072319526424102740820512752882466625121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F01AtanP5 * (q11EdgeS005G001082F01AtanDown ^ 2)) = q11EdgeS005G001082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F01AtanDown ^ 2) 5 q11EdgeS005G001082F01AtanP5 q11EdgeS005G001082F01AtanP6 q11EdgeS005G001082F01AtanP5_exact hBridge19
def q11EdgeS005G001082F01AtanSeries : QI := ⟨((20865871864512207806268484419536781669168605935979689553713461642303948449309058043009865385874597322469714481227544878354073070798487150185703506351213 : Rat) / (4095 * 2 ^ 494)), ((20865871864705901179449672371119534773898756644358977012878460567342635144639335573125625334547101568711103429455172616445298651418577276516816594496403 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS005G001082F01AtanShifted : QI := ⟨((6883205101807225027868729630176399967903196931324352796778427003259292098171516272546099764702506343203413377694179305901103666731004044341128793210126710979780380381 : Rat) / (390529632568359375 * 2 ^ 494)), ((6883205101825697067434777265821023009977247937393077837993867976242486462968103975523929895320712838792346122469470585283964623970111064639902926791650250655711656227 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS005G001082F01AtanPositive : QI := ⟨((24492372372980417868945404030301861817508477094172358825806856994337496904443419611270270302489611038280363169701006726991300418730076791057728600256448443733107246813 : Rat) / (390529632568359375 * 2 ^ 494)), ((24492372372998889908611323230896047267297431542866107429694489446962980775980384249792365255533340504294238519882899565920251151617169437299915698372399214099110852899 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS005G001082F01AtanValue : QI := ⟨((1348213990113 : Rat) / 1099511627776), ((1348213990115 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4130a298518926c2 : q11EdgeS005G001082F01AtanSeries.lo = N3.frac (20865871864512207806268484419536781669168605935979689553713461642303948449309058043009865385874597322469714481227544878354073070798487150185703506351213) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c08348ec87a00e5c : q11EdgeS005G001082F01AtanSeries.hi = N3.frac (20865871864705901179449672371119534773898756644358977012878460567342635144639335573125625334547101568711103429455172616445298651418577276516816594496403) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanSeries_exact : atser q11EdgeS005G001082F01AtanRatio = q11EdgeS005G001082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082F01AtanRatio q11EdgeS005G001082F01AtanDown q11EdgeS005G001082F01AtanUp q11EdgeS005G001082F01AtanH0 q11EdgeS005G001082F01AtanP6 q11EdgeS005G001082F01AtanSeries
    q11EdgeS005G001082F01AtanDown_exact q11EdgeS005G001082F01AtanUp_exact q11EdgeS005G001082F01AtanH0_exact q11EdgeS005G001082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F01AtanDown = N3.frac (27475444777) (274877906944) := by simp only [q11EdgeS005G001082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082F01AtanUp = N3.frac (109901779109) (1099511627776) := by simp only [q11EdgeS005G001082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082F01AtanH0 = N3.frac (773158939574120887988891789912903350534163965353266591206966416666804507100208197194562053001250451955128995042031263) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f2032801af664442
  have hBridge7 : q11EdgeS005G001082F01AtanP6 = N3.frac (185070321321330774871086073141283260265002891352096332652362096198984184570663930088009072319526424102740820512752882466625121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_65924ed33792748d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (27475444777 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G001082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (27475444777 : Int) * (773158939574120887988891789912903350534163965353266591206966416666804507100208197194562053001250451955128995042031263 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (21242885748112638356260998963180661647339695481927017523266039558822359643886474727221916011935603904639438385188836760464063351 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanH0) = N3.frac (21242885748112638356260998963180661647339695481927017523266039558822359643886474727221916011935603904639438385188836760464063351) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27475444777 : Int) * (185070321321330774871086073141283260265002891352096332652362096198984184570663930088009072319526424102740820512752882466625121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5084889393325869377121144696607111136325605327089853650974196712723151566667652265358882016390147564227137188341810646459330057596443017 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanP6) = N3.frac (5084889393325869377121144696607111136325605327089853650974196712723151566667652265358882016390147564227137188341810646459330057596443017) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5084889393325869377121144696607111136325605327089853650974196712723151566667652265358882016390147564227137188341810646459330057596443017 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5084889393325869377121144696607111136325605327089853650974196712723151566667652265358882016390147564227137188341810646459330057596443017 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanP6) / (13 : Rat)) = N3.frac (5084889393325869377121144696607111136325605327089853650974196712723151566667652265358882016390147564227137188341810646459330057596443017) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((21242885748112638356260998963180661647339695481927017523266039558822359643886474727221916011935603904639438385188836760464063351 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5084889393325869377121144696607111136325605327089853650974196712723151566667652265358882016390147564227137188341810646459330057596443017 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (20865871864512207806268484419536781669168605935979689553713461642303948449309058043009865385874597322469714481227544878354073070798487150185703506351213 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanH0) - ((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanP6) / (13 : Rat))) = N3.frac (20865871864512207806268484419536781669168605935979689553713461642303948449309058043009865385874597322469714481227544878354073070798487150185703506351213) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((21242885748112638356260998963180661647339695481927017523266039558822359643886474727221916011935603904639438385188836760464063351 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5084889393325869377121144696607111136325605327089853650974196712723151566667652265358882016390147564227137188341810646459330057596443017 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (20865871864515411286586279717244367990327468415995574685069528250104062193238073628496866006801773418140040274193007974782728411505756528121989265451923 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanH0) + ((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanP6) / (13 : Rat))) = N3.frac (20865871864515411286586279717244367990327468415995574685069528250104062193238073628496866006801773418140040274193007974782728411505756528121989265451923) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((109901779109 : Int) * 274877906944 - (27475444777 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082F01AtanUp - q11EdgeS005G001082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((20865871864515411286586279717244367990327468415995574685069528250104062193238073628496866006801773418140040274193007974782728411505756528121989265451923 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (20865871864705901179449672371119534773898756644358977012878460567342635144639335573125625334547101568711103429455172616445298651418577276516816594496403 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanH0) + ((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G001082F01AtanUp - q11EdgeS005G001082F01AtanDown)) = N3.frac (20865871864705901179449672371119534773898756644358977012878460567342635144639335573125625334547101568711103429455172616445298651418577276516816594496403) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G001082F01AtanSeries.lo = N3.frac (20865871864512207806268484419536781669168605935979689553713461642303948449309058043009865385874597322469714481227544878354073070798487150185703506351213) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4130a298518926c2
  have hBridge52 : q11EdgeS005G001082F01AtanSeries.hi = N3.frac (20865871864705901179449672371119534773898756644358977012878460567342635144639335573125625334547101568711103429455172616445298651418577276516816594496403) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c08348ec87a00e5c
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (20865871864512207806268484419536781669168605935979689553713461642303948449309058043009865385874597322469714481227544878354073070798487150185703506351213 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (20865871864512207806268484419536781669168605935979689553713461642303948449309058043009865385874597322469714481227544878354073070798487150185703506351213 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanH0) - ((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanP6) / (13 : Rat))) = q11EdgeS005G001082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (20865871864705901179449672371119534773898756644358977012878460567342635144639335573125625334547101568711103429455172616445298651418577276516816594496403 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (20865871864705901179449672371119534773898756644358977012878460567342635144639335573125625334547101568711103429455172616445298651418577276516816594496403 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanH0) + ((q11EdgeS005G001082F01AtanDown * q11EdgeS005G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G001082F01AtanUp - q11EdgeS005G001082F01AtanDown)) = q11EdgeS005G001082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a9028da15d3f7de6 : q11EdgeS005G001082F01AtanShifted.lo = N3.frac (6883205101807225027868729630176399967903196931324352796778427003259292098171516272546099764702506343203413377694179305901103666731004044341128793210126710979780380381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c3e18b0808e5326 : q11EdgeS005G001082F01AtanShifted.hi = N3.frac (6883205101825697067434777265821023009977247937393077837993867976242486462968103975523929895320712838792346122469470585283964623970111064639902926791650250655711656227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanShifted_exact : atanS q11EdgeS005G001082F01AtanReduced = q11EdgeS005G001082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082F01AtanReduced q11EdgeS005G001082F01AtanRatio q11EdgeS005G001082F01AtanIndex q11EdgeS005G001082F01AtanSeries q11EdgeS005G001082F01AtanShifted
    q11EdgeS005G001082F01AtanIndex_exact q11EdgeS005G001082F01AtanRatio_exact q11EdgeS005G001082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082F01AtanSeries.lo = N3.frac (20865871864512207806268484419536781669168605935979689553713461642303948449309058043009865385874597322469714481227544878354073070798487150185703506351213) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4130a298518926c2
  have hBridge9 : q11EdgeS005G001082F01AtanSeries.hi = N3.frac (20865871864705901179449672371119534773898756644358977012878460567342635144639335573125625334547101568711103429455172616445298651418577276516816594496403) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c08348ec87a00e5c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (20865871864512207806268484419536781669168605935979689553713461642303948449309058043009865385874597322469714481227544878354073070798487150185703506351213 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (6883205101807225027868729630176399967903196931324352796778427003259292098171516272546099764702506343203413377694179305901103666731004044341128793210126710979780380381 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G001082F01AtanSeries.lo) = N3.frac (6883205101807225027868729630176399967903196931324352796778427003259292098171516272546099764702506343203413377694179305901103666731004044341128793210126710979780380381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (20865871864705901179449672371119534773898756644358977012878460567342635144639335573125625334547101568711103429455172616445298651418577276516816594496403 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (6883205101825697067434777265821023009977247937393077837993867976242486462968103975523929895320712838792346122469470585283964623970111064639902926791650250655711656227 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G001082F01AtanSeries.hi) = N3.frac (6883205101825697067434777265821023009977247937393077837993867976242486462968103975523929895320712838792346122469470585283964623970111064639902926791650250655711656227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082F01AtanShifted.lo = N3.frac (6883205101807225027868729630176399967903196931324352796778427003259292098171516272546099764702506343203413377694179305901103666731004044341128793210126710979780380381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a9028da15d3f7de6
  have hBridge21 : q11EdgeS005G001082F01AtanShifted.hi = N3.frac (6883205101825697067434777265821023009977247937393077837993867976242486462968103975523929895320712838792346122469470585283964623970111064639902926791650250655711656227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c3e18b0808e5326
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (6883205101807225027868729630176399967903196931324352796778427003259292098171516272546099764702506343203413377694179305901103666731004044341128793210126710979780380381 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (6883205101807225027868729630176399967903196931324352796778427003259292098171516272546099764702506343203413377694179305901103666731004044341128793210126710979780380381 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G001082F01AtanSeries.lo) = q11EdgeS005G001082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (6883205101825697067434777265821023009977247937393077837993867976242486462968103975523929895320712838792346122469470585283964623970111064639902926791650250655711656227 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (6883205101825697067434777265821023009977247937393077837993867976242486462968103975523929895320712838792346122469470585283964623970111064639902926791650250655711656227 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G001082F01AtanSeries.hi) = q11EdgeS005G001082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a9b9118909f01102 : q11EdgeS005G001082F01AtanPositive.lo = N3.frac (24492372372980417868945404030301861817508477094172358825806856994337496904443419611270270302489611038280363169701006726991300418730076791057728600256448443733107246813) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_721504c479ae67d3 : q11EdgeS005G001082F01AtanPositive.hi = N3.frac (24492372372998889908611323230896047267297431542866107429694489446962980775980384249792365255533340504294238519882899565920251151617169437299915698372399214099110852899) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F01AtanPositive_exact : atanP q11EdgeS005G001082F01AtanMagnitude = q11EdgeS005G001082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082F01AtanMagnitude q11EdgeS005G001082F01AtanReduced q11EdgeS005G001082F01AtanShifted q11EdgeS005G001082F01AtanPositive
    q11EdgeS005G001082F01AtanReduced_exact q11EdgeS005G001082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F01AtanMagnitude = N3.frac (23057939192167029202741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8276051446850000000000 < (23057939192167029202741 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G001082F01AtanShifted.lo = N3.frac (6883205101807225027868729630176399967903196931324352796778427003259292098171516272546099764702506343203413377694179305901103666731004044341128793210126710979780380381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a9028da15d3f7de6
  have hBridge24 : q11EdgeS005G001082F01AtanShifted.hi = N3.frac (6883205101825697067434777265821023009977247937393077837993867976242486462968103975523929895320712838792346122469470585283964623970111064639902926791650250655711656227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c3e18b0808e5326
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (6883205101825697067434777265821023009977247937393077837993867976242486462968103975523929895320712838792346122469470585283964623970111064639902926791650250655711656227 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (24492372372980417868945404030301861817508477094172358825806856994337496904443419611270270302489611038280363169701006726991300418730076791057728600256448443733107246813 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082F01AtanShifted.hi) = N3.frac (24492372372980417868945404030301861817508477094172358825806856994337496904443419611270270302489611038280363169701006726991300418730076791057728600256448443733107246813) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (6883205101807225027868729630176399967903196931324352796778427003259292098171516272546099764702506343203413377694179305901103666731004044341128793210126710979780380381 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (24492372372998889908611323230896047267297431542866107429694489446962980775980384249792365255533340504294238519882899565920251151617169437299915698372399214099110852899 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082F01AtanShifted.lo) = N3.frac (24492372372998889908611323230896047267297431542866107429694489446962980775980384249792365255533340504294238519882899565920251151617169437299915698372399214099110852899) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G001082F01AtanPositive.lo = N3.frac (24492372372980417868945404030301861817508477094172358825806856994337496904443419611270270302489611038280363169701006726991300418730076791057728600256448443733107246813) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a9b9118909f01102
  have hBridge46 : q11EdgeS005G001082F01AtanPositive.hi = N3.frac (24492372372998889908611323230896047267297431542866107429694489446962980775980384249792365255533340504294238519882899565920251151617169437299915698372399214099110852899) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_721504c479ae67d3
  have hInt47 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (24492372372980417868945404030301861817508477094172358825806856994337496904443419611270270302489611038280363169701006726991300418730076791057728600256448443733107246813 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (24492372372980417868945404030301861817508477094172358825806856994337496904443419611270270302489611038280363169701006726991300418730076791057728600256448443733107246813 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082F01AtanShifted.hi) = q11EdgeS005G001082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (24492372372998889908611323230896047267297431542866107429694489446962980775980384249792365255533340504294238519882899565920251151617169437299915698372399214099110852899 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (24492372372998889908611323230896047267297431542866107429694489446962980775980384249792365255533340504294238519882899565920251151617169437299915698372399214099110852899 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082F01AtanShifted.lo) = q11EdgeS005G001082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G001082F01AtanValue_exact : atanI q11EdgeS005G001082F01AtanArgument = q11EdgeS005G001082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082F01AtanArgument q11EdgeS005G001082F01AtanMagnitude q11EdgeS005G001082F01AtanPositive q11EdgeS005G001082F01AtanValue
    q11EdgeS005G001082F01AtanMagnitude_exact q11EdgeS005G001082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F01AtanArgument = N3.frac (23057939192167029202741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (23057939192167029202741 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082F01AtanPositive.lo = N3.frac (24492372372980417868945404030301861817508477094172358825806856994337496904443419611270270302489611038280363169701006726991300418730076791057728600256448443733107246813) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a9b9118909f01102
  have hBridge10 : q11EdgeS005G001082F01AtanPositive.hi = N3.frac (24492372372998889908611323230896047267297431542866107429694489446962980775980384249792365255533340504294238519882899565920251151617169437299915698372399214099110852899) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_721504c479ae67d3
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1348213990113 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (24492372372980417868945404030301861817508477094172358825806856994337496904443419611270270302489611038280363169701006726991300418730076791057728600256448443733107246813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15797191933377242230554857428567627593751532637618043272733721026400078609983812516189068668287245917656656812394185530078322164732452163951455985610695045743418277888 rfl
  have hInt13 : (24492372372980417868945404030301861817508477094172358825806856994337496904443419611270270302489611038280363169701006726991300418730076791057728600256448443733107246813 : Int) * 1099511627776 < ((1348213990113 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4177121056535239312425831096437084940686763290839858075341666082452885875120781568799452413033065991561298317202939658604270742152993974063010062389304954256581722111 rfl
  have hBridge14 : (rdn q11EdgeS005G001082F01AtanPositive.lo) = N3.frac (1348213990113) 1099511627776 := root129_rdn_cert (1348213990113 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1348213990115 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (24492372372998889908611323230896047267297431542866107429694489446962980775980384249792365255533340504294238519882899565920251151617169437299915698372399214099110852899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16133101344882420164179679201830936607693441084978341705707310410789578780459275193945818473658290488893714694365461069791140747713471797751844252616503265247178522623 rfl
  have hInt17 : (24492372372998889908611323230896047267297431542866107429694489446962980775980384249792365255533340504294238519882899565920251151617169437299915698372399214099110852899 : Int) * 1099511627776 ≤ (1348213990115 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3841211645030061378801009323173775926744854843479559642368076698063385704645318891042702607662021420324240435231664118891452159171974340262621795383496734752821477376 rfl
  have hBridge18 : (rup q11EdgeS005G001082F01AtanPositive.hi) = N3.frac (1348213990115) 1099511627776 := root129_rup_cert (1348213990115 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082F01AtanValue.lo = N3.frac (1348213990113) (1099511627776) := by simp only [q11EdgeS005G001082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082F01AtanValue.hi = N3.frac (1348213990115) (1099511627776) := by simp only [q11EdgeS005G001082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1348213990113 : Int) * 1099511627776 = (1348213990113 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082F01AtanPositive.lo) = q11EdgeS005G001082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1348213990115 : Int) * 1099511627776 = (1348213990115 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082F01AtanPositive.hi) = q11EdgeS005G001082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082F01 : EV := ⟨⟨((2028141218909 : Rat) / 1099511627776), ((1014070609467 : Rat) / 549755813888)⟩, ⟨((1285162029327 : Rat) / 1099511627776), ((642581014667 : Rat) / 549755813888)⟩, ⟨((1348213990113 : Rat) / 1099511627776), ((1348213990115 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082F01AtU_exact : edge q11EdgeS005G001082F01U q11EdgeS005G001082Y = q11EdgeS005G001082F01 := by
  refine q11Edge082_exact q11EdgeS005G001082F01U q11EdgeS005G001082Y q11EdgeS005G001082F01LogArgument q11EdgeS005G001082F01AtanArgument q11EdgeS005G001082F01LogValue q11EdgeS005G001082F01AtanValue q11EdgeS005G001082F01
    q11EdgeS005G001082F01LogArgument_exact q11EdgeS005G001082F01AtanArgument_exact q11EdgeS005G001082F01LogValue_exact q11EdgeS005G001082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F01U = N3.frac (23057939192167029202741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (7612193800686790045000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (23057939192167029202741 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082F01LogValue.lo = N3.frac (1285162029327) (549755813888) := by simp only [q11EdgeS005G001082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082F01LogValue.hi = N3.frac (642581014667) (274877906944) := by simp only [q11EdgeS005G001082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1285162029327 : Int) * (1099511627776 : Int) = (1285162029327 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.lo) = N3.frac (1285162029327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (642581014667 : Int) * (549755813888 : Int) = (642581014667 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.hi) = N3.frac (642581014667) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082F01AtanValue.lo = N3.frac (1348213990113) (1099511627776) := by simp only [q11EdgeS005G001082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082F01AtanValue.hi = N3.frac (1348213990115) (1099511627776) := by simp only [q11EdgeS005G001082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1285162029327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (185650401551 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.lo) - (1 : Rat)) = N3.frac (185650401551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (23057939192167029202741 : Int) * (185650401551 : Int) * (8369695596739508629118302289920000 : Int) = (4280715669964349525351610039851291 : Int) * 7612193800686790045000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.lo) - (1 : Rat))) = N3.frac (4280715669964349525351610039851291) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (1348213990113 : Int) * (13077649369905482232997347328 : Int) = (17434200536778289445303203125 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082F01AtanValue.lo) = N3.frac (17434200536778289445303203125) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4280715669964349525351610039851291 : Int) * 13077649369905482232997347328 + (17434200536778289445303203125 : Int) * 8369695596739508629118302289920000) * (8369695596739508629118302289920000 : Int) = (15438604013502454770345660039851291 : Int) * 8369695596739508629118302289920000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F01AtanValue.lo)) = N3.frac (15438604013502454770345660039851291) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((642581014667 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (92825200779 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.hi) - (1 : Rat)) = N3.frac (92825200779) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (23057939192167029202741 : Int) * (92825200779 : Int) * (4184847798369754314559151144960000 : Int) = (2140357835062877549848389622135239 : Int) * 7612193800686790045000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.hi) - (1 : Rat))) = N3.frac (2140357835062877549848389622135239) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (1348213990115 : Int) * (13077649369905482232997347328 : Int) = (17434200536804152106074609375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082F01AtanValue.hi) = N3.frac (17434200536804152106074609375) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2140357835062877549848389622135239 : Int) * 13077649369905482232997347328 + (17434200536804152106074609375 : Int) * 4184847798369754314559151144960000) * (4184847798369754314559151144960000 : Int) = (7719302006840206223792264622135239 : Int) * 4184847798369754314559151144960000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F01AtanValue.hi)) = N3.frac (7719302006840206223792264622135239) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8369695596739508629118302289920000 : Nat) := by decide +kernel
  have hInt79 : (2028141218909 : Int) * 8369695596739508629118302289920000 ≤ (15438604013502454770345660039851291 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (15438604013502454770345660039851291 : Int) * 1099511627776 < ((2028141218909 : Int)+1) * 8369695596739508629118302289920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F01AtanValue.lo))) = N3.frac (2028141218909) 1099511627776 := root129_rdn_cert (2028141218909 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4184847798369754314559151144960000 : Nat) := by decide +kernel
  have hInt83 : ((2028141218934 : Int)-1) * 4184847798369754314559151144960000 < (7719302006840206223792264622135239 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (7719302006840206223792264622135239 : Int) * 1099511627776 ≤ (2028141218934 : Int) * 4184847798369754314559151144960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F01AtanValue.hi))) = N3.frac (2028141218934) 1099511627776 := root129_rup_cert (2028141218934 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082F01.g.lo = N3.frac (2028141218909) (1099511627776) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2028141218909 : Int) * 1099511627776 = (2028141218909 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F01AtanValue.lo))) = q11EdgeS005G001082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082F01.g.hi = N3.frac (1014070609467) (549755813888) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2028141218934 : Int) * 549755813888 = (1014070609467 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F01AtanValue.hi))) = q11EdgeS005G001082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082F01.l.lo = N3.frac (1285162029327) (1099511627776) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1285162029327 : Int) * 1099511627776 = (1285162029327 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.lo) = q11EdgeS005G001082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082F01.l.hi = N3.frac (642581014667) (549755813888) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (642581014667 : Int) * 549755813888 = (642581014667 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F01LogValue.hi) = q11EdgeS005G001082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082F01.a.lo = N3.frac (1348213990113) (1099511627776) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1348213990113 : Int) * 1099511627776 = (1348213990113 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082F01AtanValue.lo = q11EdgeS005G001082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082F01.a.hi = N3.frac (1348213990115) (1099511627776) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1348213990115 : Int) * 1099511627776 = (1348213990115 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082F01AtanValue.hi = q11EdgeS005G001082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082F01_exact : edge (q11EdgeS005G001082X + frequencyEdge 1) q11EdgeS005G001082Y = q11EdgeS005G001082F01 := by
  rw [q11EdgeS005G001082F01U_exact]
  exact q11EdgeS005G001082F01AtU_exact

end Li2Lean.P0.Q11Data
end
