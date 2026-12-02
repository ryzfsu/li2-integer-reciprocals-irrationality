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

def q11EdgeS005G001082F00U : Rat := ((15445745391480239157741 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082F00LogArgument : Rat := ((307064078249341024770664675092089785080223081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082F00AtanArgument : Rat := ((15445745391480239157741 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082F00U_exact : q11EdgeS005G001082X + frequencyEdge 0 = q11EdgeS005G001082F00U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 2 + (1 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (15445745391480239157741 : Int) * 7612193800686790045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X + frequencyEdge 0) = N3.frac (15445745391480239157741) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082F00U = N3.frac (15445745391480239157741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15445745391480239157741 : Int) * 7612193800686790045000 = (15445745391480239157741 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X + frequencyEdge 0) = q11EdgeS005G001082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082F00LogArgument_exact : q11EdgeS005G001082F00U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082F00LogArgument := by
  have hBridge1 : q11EdgeS005G001082F00U = N3.frac (15445745391480239157741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15445745391480239157741 : Int) * (15445745391480239157741 : Int) * (57945494459214397845373122565911102025000000 : Int) = (238571050698433046395742175092089785080223081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F00U * q11EdgeS005G001082F00U) = N3.frac (238571050698433046395742175092089785080223081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00U ^ 2) = (q11EdgeS005G001082F00U * q11EdgeS005G001082F00U) := pow_two q11EdgeS005G001082F00U
  have hBridge8 : (q11EdgeS005G001082F00U ^ 2) = N3.frac (238571050698433046395742175092089785080223081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((238571050698433046395742175092089785080223081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (307064078249341024770664675092089785080223081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082F00U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (307064078249341024770664675092089785080223081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082F00LogArgument = N3.frac (307064078249341024770664675092089785080223081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (307064078249341024770664675092089785080223081 : Int) * 57945494459214397845373122565911102025000000 = (307064078249341024770664675092089785080223081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082F00U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082F00AtanArgument_exact : q11EdgeS005G001082F00U / q11EdgeS005G001082Y = q11EdgeS005G001082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G001082F00U = N3.frac (15445745391480239157741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (15445745391480239157741 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (15445745391480239157741 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F00U / q11EdgeS005G001082Y) = N3.frac (15445745391480239157741) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082F00AtanArgument = N3.frac (15445745391480239157741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15445745391480239157741 : Int) * 8276051446850000000000 = (15445745391480239157741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082F00U / q11EdgeS005G001082Y) = q11EdgeS005G001082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082F00LogK : Int := 2
def q11EdgeS005G001082F00LogDown : Rat := ((1456629750329 : Rat) / 1099511627776)
def q11EdgeS005G001082F00LogUp : Rat := ((728314875165 : Rat) / 549755813888)
def q11EdgeS005G001082F00LogY : Rat := ((357118122553 : Rat) / 2556141378105)
theorem q11EdgeS005G001082F00LogK_exact : logRed q11EdgeS005G001082F00LogArgument = q11EdgeS005G001082F00LogK := by
  have hBridge1 : q11EdgeS005G001082F00LogArgument = N3.frac (307064078249341024770664675092089785080223081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (28842349059783449175360719163396512134511321 : Int) * 307064078249341024770664675092089785080223081 + (-152841034686861913063689500529006604091145664 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082F00LogArgument.num = (307064078249341024770664675092089785080223081 : Int) ∧ q11EdgeS005G001082F00LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (28842349059783449175360719163396512134511321) (-152841034686861913063689500529006604091145664) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 307064078249341024770664675092089785080223081 := by decide +kernel
  have hInt6 : (307064078249341024770664675092089785080223081 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 307064078249341024770664675092089785080223081 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 57945494459214397845373122565911102025000000 := by decide +kernel
  have hInt9 : (57945494459214397845373122565911102025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 57945494459214397845373122565911102025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (231781977836857591381492490263644408100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (307064078249341024770664675092089785080223081 : Int) * 1 * (231781977836857591381492490263644408100000000 : Int) = (307064078249341024770664675092089785080223081 : Int) * 57945494459214397845373122565911102025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F00LogArgument / pow2z (2 : Int)) = N3.frac (307064078249341024770664675092089785080223081) (231781977836857591381492490263644408100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (231781977836857591381492490263644408100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (307064078249341024770664675092089785080223081 : Int) * 3 ≤ (4 : Int) * 231781977836857591381492490263644408100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (231781977836857591381492490263644408100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 231781977836857591381492490263644408100000000 ≤ (307064078249341024770664675092089785080223081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 145 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 307064078249341024770664675092089785080223081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G001082F00LogDown_exact : rdn (q11EdgeS005G001082F00LogArgument / pow2z q11EdgeS005G001082F00LogK) = q11EdgeS005G001082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G001082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F00LogArgument = N3.frac (307064078249341024770664675092089785080223081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (231781977836857591381492490263644408100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (307064078249341024770664675092089785080223081 : Int) * 1 * (231781977836857591381492490263644408100000000 : Int) = (307064078249341024770664675092089785080223081 : Int) * 57945494459214397845373122565911102025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F00LogArgument / pow2z q11EdgeS005G001082F00LogK) = N3.frac (307064078249341024770664675092089785080223081) (231781977836857591381492490263644408100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (231781977836857591381492490263644408100000000 : Nat) := by decide +kernel
  have hInt17 : (1456629750329 : Int) * 231781977836857591381492490263644408100000000 ≤ (307064078249341024770664675092089785080223081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (307064078249341024770664675092089785080223081 : Int) * 1099511627776 < ((1456629750329 : Int)+1) * 231781977836857591381492490263644408100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082F00LogArgument / pow2z q11EdgeS005G001082F00LogK)) = N3.frac (1456629750329) 1099511627776 := root129_rdn_cert (1456629750329 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082F00LogDown = N3.frac (1456629750329) (1099511627776) := by simp only [q11EdgeS005G001082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1456629750329 : Int) * 1099511627776 = (1456629750329 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082F00LogArgument / pow2z q11EdgeS005G001082F00LogK)) = q11EdgeS005G001082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082F00LogUp_exact : rup (q11EdgeS005G001082F00LogArgument / pow2z q11EdgeS005G001082F00LogK) = q11EdgeS005G001082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G001082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F00LogArgument = N3.frac (307064078249341024770664675092089785080223081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (231781977836857591381492490263644408100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (307064078249341024770664675092089785080223081 : Int) * 1 * (231781977836857591381492490263644408100000000 : Int) = (307064078249341024770664675092089785080223081 : Int) * 57945494459214397845373122565911102025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F00LogArgument / pow2z q11EdgeS005G001082F00LogK) = N3.frac (307064078249341024770664675092089785080223081) (231781977836857591381492490263644408100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (231781977836857591381492490263644408100000000 : Nat) := by decide +kernel
  have hInt17 : ((1456629750330 : Int)-1) * 231781977836857591381492490263644408100000000 < (307064078249341024770664675092089785080223081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (307064078249341024770664675092089785080223081 : Int) * 1099511627776 ≤ (1456629750330 : Int) * 231781977836857591381492490263644408100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082F00LogArgument / pow2z q11EdgeS005G001082F00LogK)) = N3.frac (1456629750330) 1099511627776 := root129_rup_cert (1456629750330 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082F00LogUp = N3.frac (728314875165) (549755813888) := by simp only [q11EdgeS005G001082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1456629750330 : Int) * 549755813888 = (728314875165 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082F00LogArgument / pow2z q11EdgeS005G001082F00LogK)) = q11EdgeS005G001082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082F00LogY_exact : logCoordinate q11EdgeS005G001082F00LogDown = q11EdgeS005G001082F00LogY := by
  have hBridge1 : q11EdgeS005G001082F00LogDown = N3.frac (1456629750329) (1099511627776) := by simp only [q11EdgeS005G001082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1456629750329 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (357118122553 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082F00LogDown - (1 : Rat)) = N3.frac (357118122553) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1456629750329 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2556141378105 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082F00LogDown + (1 : Rat)) = N3.frac (2556141378105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (357118122553 : Int) * 1099511627776 * (2556141378105 : Int) = (357118122553 : Int) * 1099511627776 * (2556141378105 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082F00LogDown - (1 : Rat)) / (q11EdgeS005G001082F00LogDown + (1 : Rat))) = N3.frac (357118122553) (2556141378105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082F00LogDown = ((q11EdgeS005G001082F00LogDown - (1 : Rat)) / (q11EdgeS005G001082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082F00LogDown = N3.frac (357118122553) (2556141378105) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (357118122553 : Int) * 2556141378105 = (357118122553 : Int) * 2556141378105 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082F00LogDown = q11EdgeS005G001082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082F00LogH0 : Rat := ((43951122175031542537961767786598236156047418464529812806227937867425074618242705341907042750652726724626633435912573136422508 : Rat) / 43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625)
def q11EdgeS005G001082F00LogH1 : Rat := ((2254015557533015327193883511748646456157963652879416771545412754434426918729837165913686064101357587 : Rat) / 6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625)
def q11EdgeS005G001082F00LogH2 : Rat := ((207451161966027473629830316009177491411439626828912542783196211591697558368 : Rat) / 1022776295977334815446737702819052301600244866365324826900448064694671515625)
def q11EdgeS005G001082F00LogH3 : Rat := ((22707022846102967297565185329812524571785413261627 : Rat) / 156534803691898140021942360361347839898781018685625)
def q11EdgeS005G001082F00LogH4 : Rat := ((2704453569428438150090428 : Rat) / 23957482064488604769100425)
def q11EdgeS005G001082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082F00LogP1 : Rat := ((127533353455779527237809 : Rat) / 6533858744860528573391025)
def q11EdgeS005G001082F00LogP2 : Rat := ((16264756243676791882520197736274676129239120481 : Rat) / 42691310097790401824166098280367592699667550550625)
def q11EdgeS005G001082F00LogP3 : Rat := ((2074298906896929228442193270175148668726914705441444451344418489466129 : Rat) / 278938989812000404212746646223377900436430418099634043700122199462183140625)
def q11EdgeS005G001082F00LogP4 : Rat := ((264542295666223185042322264661581245405851680504069562419923785213668648049228574702433671361 : Rat) / 1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625)
def q11EdgeS005G001082F00LogP5 : Rat := ((33737966097203774087942697263956852689278041175424697801675803356593100886950174975696543385466786036201075199688049 : Rat) / 11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625)
def q11EdgeS005G001082F00LogP6 : Rat := ((4302715955153795471438613209963654744940709101146111669265558703087282233511766732732753640273491893888752202165763294886488012935438244641 : Rat) / 77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625)
theorem q11EdgeS005G001082F00LogH6_exact : hsum (q11EdgeS005G001082F00LogY ^ 2) 6 0 = q11EdgeS005G001082F00LogH6 := by
  have hBridge1 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge8 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082F00LogH5_exact : hsum (q11EdgeS005G001082F00LogY ^ 2) 5 1 = q11EdgeS005G001082F00LogH5 := by
  have hBridge1 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge8 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127533353455779527237809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6533858744860528573391025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH6)) = q11EdgeS005G001082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 5 0 q11EdgeS005G001082F00LogH6 q11EdgeS005G001082F00LogH5 q11EdgeS005G001082F00LogH6_exact hBridge32
theorem q11EdgeS005G001082F00LogH4_exact : hsum (q11EdgeS005G001082F00LogY ^ 2) 4 2 = q11EdgeS005G001082F00LogH4 := by
  have hBridge1 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge8 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F00LogH4 = N3.frac (2704453569428438150090428) (23957482064488604769100425) := by simp only [q11EdgeS005G001082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71872446193465814307301275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127533353455779527237809 : Int) * (1 : Int) * (71872446193465814307301275 : Int) = (127533353455779527237809 : Int) * 6533858744860528573391025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH5) = N3.frac (127533353455779527237809) (71872446193465814307301275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71872446193465814307301275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23957482064488604769100425 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71872446193465814307301275 + (127533353455779527237809 : Int) * 9) * (23957482064488604769100425 : Int) = (2704453569428438150090428 : Int) * 9 * 71872446193465814307301275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH5)) = N3.frac (2704453569428438150090428) (23957482064488604769100425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23957482064488604769100425 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23957482064488604769100425 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2704453569428438150090428 : Int) * 23957482064488604769100425 = (2704453569428438150090428 : Int) * 23957482064488604769100425 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH5)) = q11EdgeS005G001082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 4 1 q11EdgeS005G001082F00LogH5 q11EdgeS005G001082F00LogH4 q11EdgeS005G001082F00LogH5_exact hBridge32
theorem q11EdgeS005G001082F00LogH3_exact : hsum (q11EdgeS005G001082F00LogY ^ 2) 3 3 = q11EdgeS005G001082F00LogH3 := by
  have hBridge1 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge8 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F00LogH3 = N3.frac (22707022846102967297565185329812524571785413261627) (156534803691898140021942360361347839898781018685625) := by simp only [q11EdgeS005G001082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F00LogH4 = N3.frac (2704453569428438150090428) (23957482064488604769100425) := by simp only [q11EdgeS005G001082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23957482064488604769100425 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (156534803691898140021942360361347839898781018685625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127533353455779527237809 : Int) * (2704453569428438150090428 : Int) * (156534803691898140021942360361347839898781018685625 : Int) = (344908032974661580144848135334261729102410592252 : Int) * 6533858744860528573391025 * 23957482064488604769100425 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH4) = N3.frac (344908032974661580144848135334261729102410592252) (156534803691898140021942360361347839898781018685625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (156534803691898140021942360361347839898781018685625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (156534803691898140021942360361347839898781018685625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 156534803691898140021942360361347839898781018685625 + (344908032974661580144848135334261729102410592252 : Int) * 7) * (156534803691898140021942360361347839898781018685625 : Int) = (22707022846102967297565185329812524571785413261627 : Int) * 7 * 156534803691898140021942360361347839898781018685625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH4)) = N3.frac (22707022846102967297565185329812524571785413261627) (156534803691898140021942360361347839898781018685625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156534803691898140021942360361347839898781018685625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (156534803691898140021942360361347839898781018685625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22707022846102967297565185329812524571785413261627 : Int) * 156534803691898140021942360361347839898781018685625 = (22707022846102967297565185329812524571785413261627 : Int) * 156534803691898140021942360361347839898781018685625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH4)) = q11EdgeS005G001082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 3 2 q11EdgeS005G001082F00LogH4 q11EdgeS005G001082F00LogH3 q11EdgeS005G001082F00LogH4_exact hBridge32
theorem q11EdgeS005G001082F00LogH2_exact : hsum (q11EdgeS005G001082F00LogY ^ 2) 2 4 = q11EdgeS005G001082F00LogH2 := by
  have hBridge1 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge8 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F00LogH2 = N3.frac (207451161966027473629830316009177491411439626828912542783196211591697558368) (1022776295977334815446737702819052301600244866365324826900448064694671515625) := by simp only [q11EdgeS005G001082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F00LogH3 = N3.frac (22707022846102967297565185329812524571785413261627) (156534803691898140021942360361347839898781018685625) := by simp only [q11EdgeS005G001082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (156534803691898140021942360361347839898781018685625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1022776295977334815446737702819052301600244866365324826900448064694671515625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127533353455779527237809 : Int) * (22707022846102967297565185329812524571785413261627 : Int) * (1022776295977334815446737702819052301600244866365324826900448064694671515625 : Int) = (2895902770560510540482775445367031091390653555847577403106598652763255243 : Int) * 6533858744860528573391025 * 156534803691898140021942360361347839898781018685625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH3) = N3.frac (2895902770560510540482775445367031091390653555847577403106598652763255243) (1022776295977334815446737702819052301600244866365324826900448064694671515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1022776295977334815446737702819052301600244866365324826900448064694671515625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1022776295977334815446737702819052301600244866365324826900448064694671515625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1022776295977334815446737702819052301600244866365324826900448064694671515625 + (2895902770560510540482775445367031091390653555847577403106598652763255243 : Int) * 5) * (1022776295977334815446737702819052301600244866365324826900448064694671515625 : Int) = (207451161966027473629830316009177491411439626828912542783196211591697558368 : Int) * 5 * 1022776295977334815446737702819052301600244866365324826900448064694671515625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH3)) = N3.frac (207451161966027473629830316009177491411439626828912542783196211591697558368) (1022776295977334815446737702819052301600244866365324826900448064694671515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1022776295977334815446737702819052301600244866365324826900448064694671515625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1022776295977334815446737702819052301600244866365324826900448064694671515625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (207451161966027473629830316009177491411439626828912542783196211591697558368 : Int) * 1022776295977334815446737702819052301600244866365324826900448064694671515625 = (207451161966027473629830316009177491411439626828912542783196211591697558368 : Int) * 1022776295977334815446737702819052301600244866365324826900448064694671515625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH3)) = q11EdgeS005G001082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 2 3 q11EdgeS005G001082F00LogH3 q11EdgeS005G001082F00LogH2 q11EdgeS005G001082F00LogH3_exact hBridge32
theorem q11EdgeS005G001082F00LogH1_exact : hsum (q11EdgeS005G001082F00LogY ^ 2) 1 5 = q11EdgeS005G001082F00LogH1 := by
  have hBridge1 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge8 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F00LogH1 = N3.frac (2254015557533015327193883511748646456157963652879416771545412754434426918729837165913686064101357587) (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625) := by simp only [q11EdgeS005G001082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F00LogH2 = N3.frac (207451161966027473629830316009177491411439626828912542783196211591697558368) (1022776295977334815446737702819052301600244866365324826900448064694671515625) := by simp only [q11EdgeS005G001082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1022776295977334815446737702819052301600244866365324826900448064694671515625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127533353455779527237809 : Int) * (207451161966027473629830316009177491411439626828912542783196211591697558368 : Int) * (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 : Int) = (26456942363825548327941486397688046249189360480938979485098279811835952334769186066431936593935712 : Int) * 6533858744860528573391025 * 1022776295977334815446737702819052301600244866365324826900448064694671515625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH2) = N3.frac (26456942363825548327941486397688046249189360480938979485098279811835952334769186066431936593935712) (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 + (26456942363825548327941486397688046249189360480938979485098279811835952334769186066431936593935712 : Int) * 3) * (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 : Int) = (2254015557533015327193883511748646456157963652879416771545412754434426918729837165913686064101357587 : Int) * 3 * 6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH2)) = N3.frac (2254015557533015327193883511748646456157963652879416771545412754434426918729837165913686064101357587) (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2254015557533015327193883511748646456157963652879416771545412754434426918729837165913686064101357587 : Int) * 6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 = (2254015557533015327193883511748646456157963652879416771545412754434426918729837165913686064101357587 : Int) * 6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH2)) = q11EdgeS005G001082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 1 4 q11EdgeS005G001082F00LogH2 q11EdgeS005G001082F00LogH1 q11EdgeS005G001082F00LogH2_exact hBridge32
theorem q11EdgeS005G001082F00LogH0_exact : hsum (q11EdgeS005G001082F00LogY ^ 2) 0 6 = q11EdgeS005G001082F00LogH0 := by
  have hBridge1 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge8 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F00LogH0 = N3.frac (43951122175031542537961767786598236156047418464529812806227937867425074618242705341907042750652726724626633435912573136422508) (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625) := by simp only [q11EdgeS005G001082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F00LogH1 = N3.frac (2254015557533015327193883511748646456157963652879416771545412754434426918729837165913686064101357587) (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625) := by simp only [q11EdgeS005G001082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127533353455779527237809 : Int) * (2254015557533015327193883511748646456157963652879416771545412754434426918729837165913686064101357587 : Int) * (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 : Int) = (287462162793683998076492243778267081987939871027176901644663422840424590839407950167038947727603268633475421278601095406883 : Int) * 6533858744860528573391025 * 6682675845507569336597826076052875229726322877195433376180943423867772899185203939541762382522265625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH1) = N3.frac (287462162793683998076492243778267081987939871027176901644663422840424590839407950167038947727603268633475421278601095406883) (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 + (287462162793683998076492243778267081987939871027176901644663422840424590839407950167038947727603268633475421278601095406883 : Int) * 1) * (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 : Int) = (43951122175031542537961767786598236156047418464529812806227937867425074618242705341907042750652726724626633435912573136422508 : Int) * 1 * 43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH1)) = N3.frac (43951122175031542537961767786598236156047418464529812806227937867425074618242705341907042750652726724626633435912573136422508) (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43951122175031542537961767786598236156047418464529812806227937867425074618242705341907042750652726724626633435912573136422508 : Int) * 43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 = (43951122175031542537961767786598236156047418464529812806227937867425074618242705341907042750652726724626633435912573136422508 : Int) * 43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082F00LogY ^ 2) * q11EdgeS005G001082F00LogH1)) = q11EdgeS005G001082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 0 5 q11EdgeS005G001082F00LogH1 q11EdgeS005G001082F00LogH0 q11EdgeS005G001082F00LogH1_exact hBridge32
theorem q11EdgeS005G001082F00LogP0_exact : (q11EdgeS005G001082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082F00LogP0 := by
  have hBridge1 : q11EdgeS005G001082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082F00LogP1_exact : (q11EdgeS005G001082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082F00LogP1 := by
  have hBridge1 : q11EdgeS005G001082F00LogP1 = N3.frac (127533353455779527237809) (6533858744860528573391025) := by simp only [q11EdgeS005G001082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge10 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (127533353455779527237809 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 1 * 6533858744860528573391025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F00LogP0 * (q11EdgeS005G001082F00LogY ^ 2)) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (127533353455779527237809 : Int) * 6533858744860528573391025 = (127533353455779527237809 : Int) * 6533858744860528573391025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F00LogP0 * (q11EdgeS005G001082F00LogY ^ 2)) = q11EdgeS005G001082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 0 q11EdgeS005G001082F00LogP0 q11EdgeS005G001082F00LogP1 q11EdgeS005G001082F00LogP0_exact hBridge19
theorem q11EdgeS005G001082F00LogP2_exact : (q11EdgeS005G001082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082F00LogP2 := by
  have hBridge1 : q11EdgeS005G001082F00LogP2 = N3.frac (16264756243676791882520197736274676129239120481) (42691310097790401824166098280367592699667550550625) := by simp only [q11EdgeS005G001082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F00LogP1 = N3.frac (127533353455779527237809) (6533858744860528573391025) := by simp only [q11EdgeS005G001082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge10 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge9.trans hBridge8
  have hInt11 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42691310097790401824166098280367592699667550550625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (127533353455779527237809 : Int) * (127533353455779527237809 : Int) * (42691310097790401824166098280367592699667550550625 : Int) = (16264756243676791882520197736274676129239120481 : Int) * 6533858744860528573391025 * 6533858744860528573391025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F00LogP1 * (q11EdgeS005G001082F00LogY ^ 2)) = N3.frac (16264756243676791882520197736274676129239120481) (42691310097790401824166098280367592699667550550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42691310097790401824166098280367592699667550550625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42691310097790401824166098280367592699667550550625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16264756243676791882520197736274676129239120481 : Int) * 42691310097790401824166098280367592699667550550625 = (16264756243676791882520197736274676129239120481 : Int) * 42691310097790401824166098280367592699667550550625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F00LogP1 * (q11EdgeS005G001082F00LogY ^ 2)) = q11EdgeS005G001082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 1 q11EdgeS005G001082F00LogP1 q11EdgeS005G001082F00LogP2 q11EdgeS005G001082F00LogP1_exact hBridge19
theorem q11EdgeS005G001082F00LogP3_exact : (q11EdgeS005G001082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082F00LogP3 := by
  have hBridge1 : q11EdgeS005G001082F00LogP3 = N3.frac (2074298906896929228442193270175148668726914705441444451344418489466129) (278938989812000404212746646223377900436430418099634043700122199462183140625) := by simp only [q11EdgeS005G001082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F00LogP2 = N3.frac (16264756243676791882520197736274676129239120481) (42691310097790401824166098280367592699667550550625) := by simp only [q11EdgeS005G001082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge10 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge9.trans hBridge8
  have hInt11 : (42691310097790401824166098280367592699667550550625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (278938989812000404212746646223377900436430418099634043700122199462183140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16264756243676791882520197736274676129239120481 : Int) * (127533353455779527237809 : Int) * (278938989812000404212746646223377900436430418099634043700122199462183140625 : Int) = (2074298906896929228442193270175148668726914705441444451344418489466129 : Int) * 42691310097790401824166098280367592699667550550625 * 6533858744860528573391025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F00LogP2 * (q11EdgeS005G001082F00LogY ^ 2)) = N3.frac (2074298906896929228442193270175148668726914705441444451344418489466129) (278938989812000404212746646223377900436430418099634043700122199462183140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (278938989812000404212746646223377900436430418099634043700122199462183140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (278938989812000404212746646223377900436430418099634043700122199462183140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2074298906896929228442193270175148668726914705441444451344418489466129 : Int) * 278938989812000404212746646223377900436430418099634043700122199462183140625 = (2074298906896929228442193270175148668726914705441444451344418489466129 : Int) * 278938989812000404212746646223377900436430418099634043700122199462183140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F00LogP2 * (q11EdgeS005G001082F00LogY ^ 2)) = q11EdgeS005G001082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 2 q11EdgeS005G001082F00LogP2 q11EdgeS005G001082F00LogP3 q11EdgeS005G001082F00LogP2_exact hBridge19
theorem q11EdgeS005G001082F00LogP4_exact : (q11EdgeS005G001082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082F00LogP4 := by
  have hBridge1 : q11EdgeS005G001082F00LogP4 = N3.frac (264542295666223185042322264661581245405851680504069562419923785213668648049228574702433671361) (1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625) := by simp only [q11EdgeS005G001082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F00LogP3 = N3.frac (2074298906896929228442193270175148668726914705441444451344418489466129) (278938989812000404212746646223377900436430418099634043700122199462183140625) := by simp only [q11EdgeS005G001082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge10 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge9.trans hBridge8
  have hInt11 : (278938989812000404212746646223377900436430418099634043700122199462183140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2074298906896929228442193270175148668726914705441444451344418489466129 : Int) * (127533353455779527237809 : Int) * (1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625 : Int) = (264542295666223185042322264661581245405851680504069562419923785213668648049228574702433671361 : Int) * 278938989812000404212746646223377900436430418099634043700122199462183140625 * 6533858744860528573391025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F00LogP3 * (q11EdgeS005G001082F00LogY ^ 2)) = N3.frac (264542295666223185042322264661581245405851680504069562419923785213668648049228574702433671361) (1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (264542295666223185042322264661581245405851680504069562419923785213668648049228574702433671361 : Int) * 1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625 = (264542295666223185042322264661581245405851680504069562419923785213668648049228574702433671361 : Int) * 1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F00LogP3 * (q11EdgeS005G001082F00LogY ^ 2)) = q11EdgeS005G001082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 3 q11EdgeS005G001082F00LogP3 q11EdgeS005G001082F00LogP4 q11EdgeS005G001082F00LogP3_exact hBridge19
theorem q11EdgeS005G001082F00LogP5_exact : (q11EdgeS005G001082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082F00LogP5 := by
  have hBridge1 : q11EdgeS005G001082F00LogP5 = N3.frac (33737966097203774087942697263956852689278041175424697801675803356593100886950174975696543385466786036201075199688049) (11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625) := by simp only [q11EdgeS005G001082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F00LogP4 = N3.frac (264542295666223185042322264661581245405851680504069562419923785213668648049228574702433671361) (1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625) := by simp only [q11EdgeS005G001082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge10 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge9.trans hBridge8
  have hInt11 : (1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (264542295666223185042322264661581245405851680504069562419923785213668648049228574702433671361 : Int) * (127533353455779527237809 : Int) * (11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625 : Int) = (33737966097203774087942697263956852689278041175424697801675803356593100886950174975696543385466786036201075199688049 : Int) * 1822547957865700728163043475287147789925360784689663648049348206509392608868691983511389740687890625 * 6533858744860528573391025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F00LogP4 * (q11EdgeS005G001082F00LogY ^ 2)) = N3.frac (33737966097203774087942697263956852689278041175424697801675803356593100886950174975696543385466786036201075199688049) (11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33737966097203774087942697263956852689278041175424697801675803356593100886950174975696543385466786036201075199688049 : Int) * 11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625 = (33737966097203774087942697263956852689278041175424697801675803356593100886950174975696543385466786036201075199688049 : Int) * 11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F00LogP4 * (q11EdgeS005G001082F00LogY ^ 2)) = q11EdgeS005G001082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 4 q11EdgeS005G001082F00LogP4 q11EdgeS005G001082F00LogP5 q11EdgeS005G001082F00LogP4_exact hBridge19
theorem q11EdgeS005G001082F00LogP6_exact : (q11EdgeS005G001082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082F00LogP6 := by
  have hBridge1 : q11EdgeS005G001082F00LogP6 = N3.frac (4302715955153795471438613209963654744940709101146111669265558703087282233511766732732753640273491893888752202165763294886488012935438244641) (77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625) := by simp only [q11EdgeS005G001082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F00LogP5 = N3.frac (33737966097203774087942697263956852689278041175424697801675803356593100886950174975696543385466786036201075199688049) (11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625) := by simp only [q11EdgeS005G001082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge10 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge9.trans hBridge8
  have hInt11 : (11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33737966097203774087942697263956852689278041175424697801675803356593100886950174975696543385466786036201075199688049 : Int) * (127533353455779527237809 : Int) * (77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625 : Int) = (4302715955153795471438613209963654744940709101146111669265558703087282233511766732732753640273491893888752202165763294886488012935438244641 : Int) * 11908270912428506874514166057132718838379857798227991610340893030341268189291808379565455582615942760725406731263810556640625 * 6533858744860528573391025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F00LogP5 * (q11EdgeS005G001082F00LogY ^ 2)) = N3.frac (4302715955153795471438613209963654744940709101146111669265558703087282233511766732732753640273491893888752202165763294886488012935438244641) (77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4302715955153795471438613209963654744940709101146111669265558703087282233511766732732753640273491893888752202165763294886488012935438244641 : Int) * 77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625 = (4302715955153795471438613209963654744940709101146111669265558703087282233511766732732753640273491893888752202165763294886488012935438244641 : Int) * 77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F00LogP5 * (q11EdgeS005G001082F00LogY ^ 2)) = q11EdgeS005G001082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00LogY ^ 2) 5 q11EdgeS005G001082F00LogP5 q11EdgeS005G001082F00LogP6 q11EdgeS005G001082F00LogP5_exact hBridge19
def q11EdgeS005G001082F00LogPositive : QI := ⟨((1833494608025 : Rat) / 1099511627776), ((1833494608061 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082F00LogPositive_exact : logPos q11EdgeS005G001082F00LogArgument q11EdgeS005G001082F00LogK = q11EdgeS005G001082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082F00LogArgument q11EdgeS005G001082F00LogK q11EdgeS005G001082F00LogDown q11EdgeS005G001082F00LogUp q11EdgeS005G001082F00LogY q11EdgeS005G001082F00LogH0 q11EdgeS005G001082F00LogP6 q11EdgeS005G001082F00LogPositive
    q11EdgeS005G001082F00LogDown_exact q11EdgeS005G001082F00LogUp_exact q11EdgeS005G001082F00LogY_exact q11EdgeS005G001082F00LogH0_exact q11EdgeS005G001082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F00LogDown = N3.frac (1456629750329) (1099511627776) := by simp only [q11EdgeS005G001082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082F00LogUp = N3.frac (728314875165) (549755813888) := by simp only [q11EdgeS005G001082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082F00LogY = N3.frac (357118122553) (2556141378105) := by simp only [q11EdgeS005G001082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082F00LogH0 = N3.frac (43951122175031542537961767786598236156047418464529812806227937867425074618242705341907042750652726724626633435912573136422508) (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625) := by simp only [q11EdgeS005G001082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082F00LogP6 = N3.frac (4302715955153795471438613209963654744940709101146111669265558703087282233511766732732753640273491893888752202165763294886488012935438244641) (77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625) := by simp only [q11EdgeS005G001082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1456629750329 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2556141378105 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2556141378105 ≤ (357118122553 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G001082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (357118122553 : Int) * (43951122175031542537961767786598236156047418464529812806227937867425074618242705341907042750652726724626633435912573136422508 : Int) * (111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625 : Int) = (15695742235244790324712463243242916450548977619295232773256657556991577264062768135789427059761410683188832362534033764726508799931622924 : Int) * 2556141378105 * 43663660012237858539885275542819969074059478593502635904583274444584650027403297391740003802925123455993158014633972041015625 := by decide +kernel
  have hBridge21 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0) = N3.frac (15695742235244790324712463243242916450548977619295232773256657556991577264062768135789427059761410683188832362534033764726508799931622924) (111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (15695742235244790324712463243242916450548977619295232773256657556991577264062768135789427059761410683188832362534033764726508799931622924 : Int) * (111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625 : Int) = (31391484470489580649424926486485832901097955238590465546513315113983154528125536271578854119522821366377664725068067529453017599863245848 : Int) * 1 * 111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0)) = N3.frac (31391484470489580649424926486485832901097955238590465546513315113983154528125536271578854119522821366377664725068067529453017599863245848) (111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (198885590056005051853022966221767269632609616681489986765936880890784579077229425893526147858597926421089772554092171885828485057546764835949226504118970947265625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (357118122553 : Int) * (4302715955153795471438613209963654744940709101146111669265558703087282233511766732732753640273491893888752202165763294886488012935438244641 : Int) * (198885590056005051853022966221767269632609616681489986765936880890784579077229425893526147858597926421089772554092171885828485057546764835949226504118970947265625 : Int) = (1536577843783361583132311083532165175879516109501819579864201196431139796122954675627603911104345754599015480681281688364061904427243284326467833488473 : Int) * 2556141378105 * 77806960037339265296734437263043340836678113464520108735614024191718673605032094263526991017993525225192161654153620493577548473815724227988525390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) = N3.frac (1536577843783361583132311083532165175879516109501819579864201196431139796122954675627603911104345754599015480681281688364061904427243284326467833488473) (198885590056005051853022966221767269632609616681489986765936880890784579077229425893526147858597926421089772554092171885828485057546764835949226504118970947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2556141378105 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (357118122553 : Int) * (357118122553 : Int) * (6533858744860528573391025 : Int) = (127533353455779527237809 : Int) * 2556141378105 * 2556141378105 := by decide +kernel
  have hBridge36 : (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) = N3.frac (127533353455779527237809) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G001082F00LogY ^ 2) = (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogY) := pow_two q11EdgeS005G001082F00LogY
  have hBridge38 : (q11EdgeS005G001082F00LogY ^ 2) = N3.frac (127533353455779527237809) (6533858744860528573391025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6533858744860528573391025 - (127533353455779527237809 : Int) * 1) * (6533858744860528573391025 : Int) = (6406325391404749046153216 : Int) * 1 * 6533858744860528573391025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2)) = N3.frac (6406325391404749046153216) (6533858744860528573391025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (198885590056005051853022966221767269632609616681489986765936880890784579077229425893526147858597926421089772554092171885828485057546764835949226504118970947265625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6533858744860528573391025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (195003573740022513327604790300925108150707755111463397577306506518519478759507393003506483182733368104815575671597935649929266175480205703133447533363200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6406325391404749046153216 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1536577843783361583132311083532165175879516109501819579864201196431139796122954675627603911104345754599015480681281688364061904427243284326467833488473 : Int) * 6533858744860528573391025 * (195003573740022513327604790300925108150707755111463397577306506518519478759507393003506483182733368104815575671597935649929266175480205703133447533363200000000000 : Int) = (1536577843783361583132311083532165175879516109501819579864201196431139796122954675627603911104345754599015480681281688364061904427243284326467833488473 : Int) * 198885590056005051853022966221767269632609616681489986765936880890784579077229425893526147858597926421089772554092171885828485057546764835949226504118970947265625 * (6406325391404749046153216 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2))) = N3.frac (1536577843783361583132311083532165175879516109501819579864201196431139796122954675627603911104345754599015480681281688364061904427243284326467833488473) (195003573740022513327604790300925108150707755111463397577306506518519478759507393003506483182733368104815575671597935649929266175480205703133447533363200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (195003573740022513327604790300925108150707755111463397577306506518519478759507393003506483182733368104815575671597935649929266175480205703133447533363200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (97501786870011256663802395150462554075353877555731698788653253259259739379753696501753241591366684052407787835798967824964633087740102851566723766681600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1536577843783361583132311083532165175879516109501819579864201196431139796122954675627603911104345754599015480681281688364061904427243284326467833488473 : Int) * (97501786870011256663802395150462554075353877555731698788653253259259739379753696501753241591366684052407787835798967824964633087740102851566723766681600000000000 : Int) = (1536577843783361583132311083532165175879516109501819579864201196431139796122954675627603911104345754599015480681281688364061904427243284326467833488473 : Int) * 1 * 195003573740022513327604790300925108150707755111463397577306506518519478759507393003506483182733368104815575671597935649929266175480205703133447533363200000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2)))) = N3.frac (1536577843783361583132311083532165175879516109501819579864201196431139796122954675627603911104345754599015480681281688364061904427243284326467833488473) (97501786870011256663802395150462554075353877555731698788653253259259739379753696501753241591366684052407787835798967824964633087740102851566723766681600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G001082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G001082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G001082F00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G001082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((728314875165 : Int) * 1099511627776 - (1456629750329 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G001082F00LogUp - q11EdgeS005G001082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1456629750329 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1456629750329 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1456629750329 : Int) = (1 : Int) * 1099511627776 * (1456629750329 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G001082F00LogUp - q11EdgeS005G001082F00LogDown) / q11EdgeS005G001082F00LogDown) = N3.frac (1) (1456629750329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (97501786870011256663802395150462554075353877555731698788653253259259739379753696501753241591366684052407787835798967824964633087740102851566723766681600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1072519655570123823301826346655088094828892653113048686675185785851857133177290661519285657505033524576485666193788646074610963965141131367233961433497600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((31391484470489580649424926486485832901097955238590465546513315113983154528125536271578854119522821366377664725068067529453017599863245848 : Int) * 97501786870011256663802395150462554075353877555731698788653253259259739379753696501753241591366684052407787835798967824964633087740102851566723766681600000000000 - (1536577843783361583132311083532165175879516109501819579864201196431139796122954675627603911104345754599015480681281688364061904427243284326467833488473 : Int) * 111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625) * (1072519655570123823301826346655088094828892653113048686675185785851857133177290661519285657505033524576485666193788646074610963965141131367233961433497600000000000 : Int) = (301656096038875539886559012641706489144488060143753001180905624259659814370753302936558276742484186388980403988713599845837271259544576271814711772442015957397549 : Int) * 111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625 * 97501786870011256663802395150462554075353877555731698788653253259259739379753696501753241591366684052407787835798967824964633087740102851566723766681600000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2))))) = N3.frac (301656096038875539886559012641706489144488060143753001180905624259659814370753302936558276742484186388980403988713599845837271259544576271814711772442015957397549) (1072519655570123823301826346655088094828892653113048686675185785851857133177290661519285657505033524576485666193788646074610963965141131367233961433497600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G001082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1072519655570123823301826346655088094828892653113048686675185785851857133177290661519285657505033524576485666193788646074610963965141131367233961433497600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((301656096038875539886559012641706489144488060143753001180905624259659814370753302936558276742484186388980403988713599845837271259544576271814711772442015957397549 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1072519655570123823301826346655088094828892653113048686675185785851857133177290661519285657505033524576485666193788646074610963965141131367233961433497600000000000) * (10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000 : Int) = (17465664519003764466988007404966292547137686744848862368768076381047870442282784314487169985692635534465004316034005345798821386895332428329623216007380698159711582041541 : Int) * 1072519655570123823301826346655088094828892653113048686675185785851857133177290661519285657505033524576485666193788646074610963965141131367233961433497600000000000 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2))))) + ((q11EdgeS005G001082F00LogK : Rat) * L2.lo)) = N3.frac (17465664519003764466988007404966292547137686744848862368768076381047870442282784314487169985692635534465004316034005345798821386895332428329623216007380698159711582041541) (10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (97501786870011256663802395150462554075353877555731698788653253259259739379753696501753241591366684052407787835798967824964633087740102851566723766681600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((31391484470489580649424926486485832901097955238590465546513315113983154528125536271578854119522821366377664725068067529453017599863245848 : Int) * 97501786870011256663802395150462554075353877555731698788653253259259739379753696501753241591366684052407787835798967824964633087740102851566723766681600000000000 + (1536577843783361583132311083532165175879516109501819579864201196431139796122954675627603911104345754599015480681281688364061904427243284326467833488473 : Int) * 111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625) * (214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000 : Int) = (60331219214536050489958593494123466596439138802620471117989131003334448138447675690252655921258294486655202117978388084165093680710787633842812805524861658828791 : Int) * 111610488076789860893196391334621487686879876418733574840091544424514035775375790609543445364666965900929611248977507050071719271337890625 * 97501786870011256663802395150462554075353877555731698788653253259259739379753696501753241591366684052407787835798967824964633087740102851566723766681600000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2))))) = N3.frac (60331219214536050489958593494123466596439138802620471117989131003334448138447675690252655921258294486655202117978388084165093680710787633842812805524861658828791) (214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1456629750329 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((60331219214536050489958593494123466596439138802620471117989131003334448138447675690252655921258294486655202117978388084165093680710787633842812805524861658828791 : Int) * 1456629750329 + (1 : Int) * 214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000) * (214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000 : Int) = (60331219214683310925265215565685911759863113330258184758692818367637919225945737183812426961855736945278917675091027528024248247741469480235098764815741658828791 : Int) * 214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000 * 1456629750329 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2))))) + ((q11EdgeS005G001082F00LogUp - q11EdgeS005G001082F00LogDown) / q11EdgeS005G001082F00LogDown)) = N3.frac (60331219214683310925265215565685911759863113330258184758692818367637919225945737183812426961855736945278917675091027528024248247741469480235098764815741658828791) (214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G001082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((60331219214683310925265215565685911759863113330258184758692818367637919225945737183812426961855736945278917675091027528024248247741469480235098764815741658828791 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000) * (10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000 : Int) = (17465664519341079064076992800453239005159475408919644583633469475625564574434403011305603309258544515524113258433923361848010266890941299633431848620339434482766991444539 : Int) * 214503931114024764660365269331017618965778530622609737335037157170371426635458132303857131501006704915297133238757729214922192793028226273446792286699520000000000 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2))))) + ((q11EdgeS005G001082F00LogUp - q11EdgeS005G001082F00LogDown) / q11EdgeS005G001082F00LogDown)) + ((q11EdgeS005G001082F00LogK : Rat) * L2.hi)) = N3.frac (17465664519341079064076992800453239005159475408919644583633469475625564574434403011305603309258544515524113258433923361848010266890941299633431848620339434482766991444539) (10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1833494608025 : Int) * 10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000 ≤ (17465664519003764466988007404966292547137686744848862368768076381047870442282784314487169985692635534465004316034005345798821386895332428329623216007380698159711582041541 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (17465664519003764466988007404966292547137686744848862368768076381047870442282784314487169985692635534465004316034005345798821386895332428329623216007380698159711582041541 : Int) * 1099511627776 < ((1833494608025 : Int)+1) * 10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2))))) + ((q11EdgeS005G001082F00LogK : Rat) * L2.lo))) = N3.frac (1833494608025) 1099511627776 := root129_rdn_cert (1833494608025 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1833494608061 : Int)-1) * 10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000 < (17465664519341079064076992800453239005159475408919644583633469475625564574434403011305603309258544515524113258433923361848010266890941299633431848620339434482766991444539 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (17465664519341079064076992800453239005159475408919644583633469475625564574434403011305603309258544515524113258433923361848010266890941299633431848620339434482766991444539 : Int) * 1099511627776 ≤ (1833494608061 : Int) * 10473824761426990461931897916553594676063404815557116080812361189959542316184479116399273999072593013442242833923717246822372694972081361008144154624000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2))))) + ((q11EdgeS005G001082F00LogUp - q11EdgeS005G001082F00LogDown) / q11EdgeS005G001082F00LogDown)) + ((q11EdgeS005G001082F00LogK : Rat) * L2.hi))) = N3.frac (1833494608061) 1099511627776 := root129_rup_cert (1833494608061 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G001082F00LogPositive.lo = N3.frac (1833494608025) (1099511627776) := by simp only [q11EdgeS005G001082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G001082F00LogPositive.hi = N3.frac (1833494608061) (1099511627776) := by simp only [q11EdgeS005G001082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1833494608025 : Int) * 1099511627776 = (1833494608025 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2))))) + ((q11EdgeS005G001082F00LogK : Rat) * L2.lo))) = q11EdgeS005G001082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1833494608061 : Int) * 1099511627776 = (1833494608061 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F00LogY * q11EdgeS005G001082F00LogP6) / ((1 : Rat) - (q11EdgeS005G001082F00LogY ^ 2))))) + ((q11EdgeS005G001082F00LogUp - q11EdgeS005G001082F00LogDown) / q11EdgeS005G001082F00LogDown)) + ((q11EdgeS005G001082F00LogK : Rat) * L2.hi))) = q11EdgeS005G001082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G001082F00LogValue : QI := ⟨((1833494608025 : Rat) / 1099511627776), ((1833494608061 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082F00LogValue_exact : logI q11EdgeS005G001082F00LogArgument = q11EdgeS005G001082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082F00LogArgument q11EdgeS005G001082F00LogK q11EdgeS005G001082F00LogPositive q11EdgeS005G001082F00LogValue q11EdgeS005G001082F00LogK_exact q11EdgeS005G001082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F00LogArgument = N3.frac (307064078249341024770664675092089785080223081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (307064078249341024770664675092089785080223081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082F00LogPositive.lo = N3.frac (1833494608025) (1099511627776) := by simp only [q11EdgeS005G001082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082F00LogPositive.hi = N3.frac (1833494608061) (1099511627776) := by simp only [q11EdgeS005G001082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082F00LogValue.lo = N3.frac (1833494608025) (1099511627776) := by simp only [q11EdgeS005G001082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082F00LogValue.hi = N3.frac (1833494608061) (1099511627776) := by simp only [q11EdgeS005G001082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1833494608025 : Int) * 1099511627776 = (1833494608025 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082F00LogPositive.lo = q11EdgeS005G001082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1833494608061 : Int) * 1099511627776 = (1833494608061 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082F00LogPositive.hi = q11EdgeS005G001082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082F00AtanMagnitude : Rat := ((15445745391480239157741 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082F00AtanReduced : Rat := ((8276051446850000000000 : Rat) / 15445745391480239157741)
def q11EdgeS005G001082F00AtanRatio : Rat := ((1106357502219760842259 : Rat) / 39167542229810478315482)
def q11EdgeS005G001082F00AtanDown : Rat := ((31057678601 : Rat) / 1099511627776)
def q11EdgeS005G001082F00AtanUp : Rat := ((15528839301 : Rat) / 549755813888)
def q11EdgeS005G001082F00AtanIndex : Nat := 2
theorem q11EdgeS005G001082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082F00AtanArgument = q11EdgeS005G001082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082F00AtanArgument = N3.frac (15445745391480239157741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (15445745391480239157741 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082F00AtanMagnitude = N3.frac (15445745391480239157741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15445745391480239157741 : Int) * 8276051446850000000000 = (15445745391480239157741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082F00AtanArgument = q11EdgeS005G001082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082F00AtanMagnitude = q11EdgeS005G001082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G001082F00AtanMagnitude = N3.frac (15445745391480239157741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8276051446850000000000 < (15445745391480239157741 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (15445745391480239157741 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15445745391480239157741 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8276051446850000000000 * (15445745391480239157741 : Int) = (8276051446850000000000 : Int) * 1 * (15445745391480239157741 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G001082F00AtanMagnitude) = N3.frac (8276051446850000000000) (15445745391480239157741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G001082F00AtanReduced = N3.frac (8276051446850000000000) (15445745391480239157741) := by simp only [q11EdgeS005G001082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (15445745391480239157741 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (15445745391480239157741 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8276051446850000000000 : Int) * 15445745391480239157741 = (8276051446850000000000 : Int) * 15445745391480239157741 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G001082F00AtanMagnitude) = q11EdgeS005G001082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G001082F00AtanIndex_exact : atIdx q11EdgeS005G001082F00AtanReduced = q11EdgeS005G001082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G001082F00AtanReduced = N3.frac (8276051446850000000000) (15445745391480239157741) := by simp only [q11EdgeS005G001082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (15445745391480239157741 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 15445745391480239157741 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (15445745391480239157741 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 15445745391480239157741 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (15445745391480239157741 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (8276051446850000000000 : Int) * 8 < (5 : Int) * 15445745391480239157741 := by decide +kernel
  have hBridge37 : q11EdgeS005G001082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G001082F00AtanIndex]
theorem q11EdgeS005G001082F00AtanRatio_exact : (q11EdgeS005G001082F00AtanReduced - (q11EdgeS005G001082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082F00AtanReduced * ((q11EdgeS005G001082F00AtanIndex : Rat) / 4)) = q11EdgeS005G001082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G001082F00AtanReduced = N3.frac (8276051446850000000000) (15445745391480239157741) := by simp only [q11EdgeS005G001082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G001082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G001082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G001082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15445745391480239157741 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30891490782960478315482 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8276051446850000000000 : Int) * 2 - (1 : Int) * 15445745391480239157741) * (30891490782960478315482 : Int) = (1106357502219760842259 : Int) * 15445745391480239157741 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082F00AtanReduced - ((q11EdgeS005G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1106357502219760842259) (30891490782960478315482) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15445745391480239157741 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15445745391480239157741 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8276051446850000000000 : Int) * (1 : Int) * (15445745391480239157741 : Int) = (4138025723425000000000 : Int) * 15445745391480239157741 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F00AtanReduced * ((q11EdgeS005G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4138025723425000000000) (15445745391480239157741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15445745391480239157741 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15445745391480239157741 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 15445745391480239157741 + (4138025723425000000000 : Int) * 1) * (15445745391480239157741 : Int) = (19583771114905239157741 : Int) * 1 * 15445745391480239157741 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082F00AtanReduced * ((q11EdgeS005G001082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19583771114905239157741) (15445745391480239157741) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30891490782960478315482 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (15445745391480239157741 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39167542229810478315482 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19583771114905239157741 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1106357502219760842259 : Int) * 15445745391480239157741 * (39167542229810478315482 : Int) = (1106357502219760842259 : Int) * 30891490782960478315482 * (19583771114905239157741 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082F00AtanReduced - ((q11EdgeS005G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082F00AtanReduced * ((q11EdgeS005G001082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1106357502219760842259) (39167542229810478315482) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082F00AtanRatio = N3.frac (1106357502219760842259) (39167542229810478315482) := by simp only [q11EdgeS005G001082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (39167542229810478315482 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (39167542229810478315482 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1106357502219760842259 : Int) * 39167542229810478315482 = (1106357502219760842259 : Int) * 39167542229810478315482 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082F00AtanReduced - ((q11EdgeS005G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082F00AtanReduced * ((q11EdgeS005G001082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082F00AtanDown_exact : rdn q11EdgeS005G001082F00AtanRatio = q11EdgeS005G001082F00AtanDown := by
  have hBridge1 : q11EdgeS005G001082F00AtanRatio = N3.frac (1106357502219760842259) (39167542229810478315482) := by simp only [q11EdgeS005G001082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (39167542229810478315482 : Nat) := by decide +kernel
  have hInt3 : (31057678601 : Int) * 39167542229810478315482 ≤ (1106357502219760842259 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1106357502219760842259 : Int) * 1099511627776 < ((31057678601 : Int)+1) * 39167542229810478315482 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082F00AtanRatio) = N3.frac (31057678601) 1099511627776 := root129_rdn_cert (31057678601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (31057678601 : Int) * 1099511627776 = (31057678601 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082F00AtanRatio) = q11EdgeS005G001082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082F00AtanUp_exact : rup q11EdgeS005G001082F00AtanRatio = q11EdgeS005G001082F00AtanUp := by
  have hBridge1 : q11EdgeS005G001082F00AtanRatio = N3.frac (1106357502219760842259) (39167542229810478315482) := by simp only [q11EdgeS005G001082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (39167542229810478315482 : Nat) := by decide +kernel
  have hInt3 : ((31057678602 : Int)-1) * 39167542229810478315482 < (1106357502219760842259 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1106357502219760842259 : Int) * 1099511627776 ≤ (31057678602 : Int) * 39167542229810478315482 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082F00AtanRatio) = N3.frac (31057678602) 1099511627776 := root129_rup_cert (31057678602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082F00AtanUp = N3.frac (15528839301) (549755813888) := by simp only [q11EdgeS005G001082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (31057678602 : Int) * 549755813888 = (15528839301 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082F00AtanRatio) = q11EdgeS005G001082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082F00AtanH0 : Rat := ((8945117286040530421373703853614758783444939787506264020747849382240478040761432339764486814016425746065936550925353544840853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G001082F00AtanH1 : Rat := ((2465884644025303173508090587322041133809801097987090027254747287605901033241303503768026899930510587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G001082F00AtanH2 : Rat := ((1223727630142615494619547499012448898423518769104220390428764809682100735093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G001082F00AtanH3 : Rat := ((144598930631283976663936248845885146814071244171935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G001082F00AtanH4 : Rat := ((13289502801160173801913127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G001082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082F00AtanP1 : Rat := ((964579400083013317201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G001082F00AtanP2 : Rat := ((930413419064505871402391729632713842474401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G001082F00AtanP3 : Rat := ((897457617590426339018664939717138997907711737371190996935471601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G001082F00AtanP4 : Rat := ((865669130375303817718308235335175700018698245855981138887884519717379122942340308801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G001082F00AtanP5 : Rat := ((835006610447794397423394046651658781223585439707534192474137163343850917991405181664270971887785704986001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G001082F00AtanP6 : Rat := ((805430175371083919808053572446967903290086451640360067865154337125322647495044261374689051638148357921711161484916308277503201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G001082F00AtanH6_exact : hsum (-q11EdgeS005G001082F00AtanDown ^ 2) 6 0 = q11EdgeS005G001082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge8 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (-964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082F00AtanH5_exact : hsum (-q11EdgeS005G001082F00AtanDown ^ 2) 5 1 = q11EdgeS005G001082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge8 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (-964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-964579400083013317201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH6)) = q11EdgeS005G001082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F00AtanDown ^ 2) 5 0 q11EdgeS005G001082F00AtanH6 q11EdgeS005G001082F00AtanH5 q11EdgeS005G001082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6feae8f2a6036c0 : q11EdgeS005G001082F00AtanH4 = N3.frac (13289502801160173801913127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanH4_exact : hsum (-q11EdgeS005G001082F00AtanDown ^ 2) 4 2 = q11EdgeS005G001082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge8 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (-964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F00AtanH4 = N3.frac (13289502801160173801913127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6feae8f2a6036c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-964579400083013317201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-964579400083013317201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH5) = N3.frac (-964579400083013317201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-964579400083013317201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289502801160173801913127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH5)) = N3.frac (13289502801160173801913127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289502801160173801913127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289502801160173801913127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH5)) = q11EdgeS005G001082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F00AtanDown ^ 2) 4 1 q11EdgeS005G001082F00AtanH5 q11EdgeS005G001082F00AtanH4 q11EdgeS005G001082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_433ed827d84424b8 : q11EdgeS005G001082F00AtanH3 = N3.frac (144598930631283976663936248845885146814071244171935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanH3_exact : hsum (-q11EdgeS005G001082F00AtanDown ^ 2) 3 3 = q11EdgeS005G001082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge8 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (-964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F00AtanH3 = N3.frac (144598930631283976663936248845885146814071244171935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_433ed827d84424b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F00AtanH4 = N3.frac (13289502801160173801913127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6feae8f2a6036c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-964579400083013317201 : Int) * (13289502801160173801913127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12818780639344605461221370432410304552296797527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH4) = N3.frac (-12818780639344605461221370432410304552296797527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12818780639344605461221370432410304552296797527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144598930631283976663936248845885146814071244171935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH4)) = N3.frac (144598930631283976663936248845885146814071244171935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144598930631283976663936248845885146814071244171935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144598930631283976663936248845885146814071244171935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH4)) = q11EdgeS005G001082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F00AtanDown ^ 2) 3 2 q11EdgeS005G001082F00AtanH4 q11EdgeS005G001082F00AtanH3 q11EdgeS005G001082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7664f9d354a83ced : q11EdgeS005G001082F00AtanH2 = N3.frac (1223727630142615494619547499012448898423518769104220390428764809682100735093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanH2_exact : hsum (-q11EdgeS005G001082F00AtanDown ^ 2) 2 4 = q11EdgeS005G001082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge8 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (-964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F00AtanH2 = N3.frac (1223727630142615494619547499012448898423518769104220390428764809682100735093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7664f9d354a83ced
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F00AtanH3 = N3.frac (144598930631283976663936248845885146814071244171935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_433ed827d84424b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-964579400083013317201 : Int) * (144598930631283976663936248845885146814071244171935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-139477149760969156335533800478726608985514286116709509901657562736953935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH3) = N3.frac (-139477149760969156335533800478726608985514286116709509901657562736953935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-139477149760969156335533800478726608985514286116709509901657562736953935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223727630142615494619547499012448898423518769104220390428764809682100735093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH3)) = N3.frac (1223727630142615494619547499012448898423518769104220390428764809682100735093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223727630142615494619547499012448898423518769104220390428764809682100735093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223727630142615494619547499012448898423518769104220390428764809682100735093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH3)) = q11EdgeS005G001082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F00AtanDown ^ 2) 2 3 q11EdgeS005G001082F00AtanH3 q11EdgeS005G001082F00AtanH2 q11EdgeS005G001082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_11da27b811d93fd8 : q11EdgeS005G001082F00AtanH1 = N3.frac (2465884644025303173508090587322041133809801097987090027254747287605901033241303503768026899930510587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanH1_exact : hsum (-q11EdgeS005G001082F00AtanDown ^ 2) 1 5 = q11EdgeS005G001082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge8 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (-964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F00AtanH1 = N3.frac (2465884644025303173508090587322041133809801097987090027254747287605901033241303503768026899930510587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11da27b811d93fd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F00AtanH2 = N3.frac (1223727630142615494619547499012448898423518769104220390428764809682100735093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7664f9d354a83ced
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-964579400083013317201 : Int) * (1223727630142615494619547499012448898423518769104220390428764809682100735093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1180382463347971658159483303791558556322625334843922034085769428762750035336331508494310481234693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH2) = N3.frac (-1180382463347971658159483303791558556322625334843922034085769428762750035336331508494310481234693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1180382463347971658159483303791558556322625334843922034085769428762750035336331508494310481234693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465884644025303173508090587322041133809801097987090027254747287605901033241303503768026899930510587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH2)) = N3.frac (2465884644025303173508090587322041133809801097987090027254747287605901033241303503768026899930510587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465884644025303173508090587322041133809801097987090027254747287605901033241303503768026899930510587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465884644025303173508090587322041133809801097987090027254747287605901033241303503768026899930510587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH2)) = q11EdgeS005G001082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F00AtanDown ^ 2) 1 4 q11EdgeS005G001082F00AtanH2 q11EdgeS005G001082F00AtanH1 q11EdgeS005G001082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e91fc1487b7aaf1 : q11EdgeS005G001082F00AtanH0 = N3.frac (8945117286040530421373703853614758783444939787506264020747849382240478040761432339764486814016425746065936550925353544840853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanH0_exact : hsum (-q11EdgeS005G001082F00AtanDown ^ 2) 0 6 = q11EdgeS005G001082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge8 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (-964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F00AtanH0 = N3.frac (8945117286040530421373703853614758783444939787506264020747849382240478040761432339764486814016425746065936550925353544840853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e91fc1487b7aaf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F00AtanH1 = N3.frac (2465884644025303173508090587322041133809801097987090027254747287605901033241303503768026899930510587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11da27b811d93fd8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-964579400083013317201 : Int) * (2465884644025303173508090587322041133809801097987090027254747287605901033241303503768026899930510587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2378541530607841784056077375677361107490784646995451210385288172865969526922399627234335099251839859467939960216519706987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH1) = N3.frac (-2378541530607841784056077375677361107490784646995451210385288172865969526922399627234335099251839859467939960216519706987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2378541530607841784056077375677361107490784646995451210385288172865969526922399627234335099251839859467939960216519706987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945117286040530421373703853614758783444939787506264020747849382240478040761432339764486814016425746065936550925353544840853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH1)) = N3.frac (8945117286040530421373703853614758783444939787506264020747849382240478040761432339764486814016425746065936550925353544840853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945117286040530421373703853614758783444939787506264020747849382240478040761432339764486814016425746065936550925353544840853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945117286040530421373703853614758783444939787506264020747849382240478040761432339764486814016425746065936550925353544840853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082F00AtanDown ^ 2)) * q11EdgeS005G001082F00AtanH1)) = q11EdgeS005G001082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F00AtanDown ^ 2) 0 5 q11EdgeS005G001082F00AtanH1 q11EdgeS005G001082F00AtanH0 q11EdgeS005G001082F00AtanH1_exact hBridge33
theorem q11EdgeS005G001082F00AtanP0_exact : (q11EdgeS005G001082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G001082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ec02348612303c79 : q11EdgeS005G001082F00AtanP1 = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanP1_exact : (q11EdgeS005G001082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G001082F00AtanP1 = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec02348612303c79
  have hBridge2 : q11EdgeS005G001082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge10 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (964579400083013317201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F00AtanP0 * (q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (964579400083013317201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (964579400083013317201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F00AtanP0 * (q11EdgeS005G001082F00AtanDown ^ 2)) = q11EdgeS005G001082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00AtanDown ^ 2) 0 q11EdgeS005G001082F00AtanP0 q11EdgeS005G001082F00AtanP1 q11EdgeS005G001082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ced9025828cc3dae : q11EdgeS005G001082F00AtanP2 = N3.frac (930413419064505871402391729632713842474401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanP2_exact : (q11EdgeS005G001082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G001082F00AtanP2 = N3.frac (930413419064505871402391729632713842474401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ced9025828cc3dae
  have hBridge2 : q11EdgeS005G001082F00AtanP1 = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec02348612303c79
  have hBridge3 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge10 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (964579400083013317201 : Int) * (964579400083013317201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (930413419064505871402391729632713842474401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F00AtanP1 * (q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (930413419064505871402391729632713842474401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (930413419064505871402391729632713842474401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (930413419064505871402391729632713842474401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F00AtanP1 * (q11EdgeS005G001082F00AtanDown ^ 2)) = q11EdgeS005G001082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00AtanDown ^ 2) 1 q11EdgeS005G001082F00AtanP1 q11EdgeS005G001082F00AtanP2 q11EdgeS005G001082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_edc928f2d263bb01 : q11EdgeS005G001082F00AtanP3 = N3.frac (897457617590426339018664939717138997907711737371190996935471601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanP3_exact : (q11EdgeS005G001082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G001082F00AtanP3 = N3.frac (897457617590426339018664939717138997907711737371190996935471601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edc928f2d263bb01
  have hBridge2 : q11EdgeS005G001082F00AtanP2 = N3.frac (930413419064505871402391729632713842474401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ced9025828cc3dae
  have hBridge3 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge10 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (930413419064505871402391729632713842474401 : Int) * (964579400083013317201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (897457617590426339018664939717138997907711737371190996935471601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F00AtanP2 * (q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (897457617590426339018664939717138997907711737371190996935471601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (897457617590426339018664939717138997907711737371190996935471601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (897457617590426339018664939717138997907711737371190996935471601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F00AtanP2 * (q11EdgeS005G001082F00AtanDown ^ 2)) = q11EdgeS005G001082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00AtanDown ^ 2) 2 q11EdgeS005G001082F00AtanP2 q11EdgeS005G001082F00AtanP3 q11EdgeS005G001082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cbcf1db99c70a4c0 : q11EdgeS005G001082F00AtanP4 = N3.frac (865669130375303817718308235335175700018698245855981138887884519717379122942340308801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanP4_exact : (q11EdgeS005G001082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G001082F00AtanP4 = N3.frac (865669130375303817718308235335175700018698245855981138887884519717379122942340308801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cbcf1db99c70a4c0
  have hBridge2 : q11EdgeS005G001082F00AtanP3 = N3.frac (897457617590426339018664939717138997907711737371190996935471601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edc928f2d263bb01
  have hBridge3 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge10 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (897457617590426339018664939717138997907711737371190996935471601 : Int) * (964579400083013317201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (865669130375303817718308235335175700018698245855981138887884519717379122942340308801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F00AtanP3 * (q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (865669130375303817718308235335175700018698245855981138887884519717379122942340308801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (865669130375303817718308235335175700018698245855981138887884519717379122942340308801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (865669130375303817718308235335175700018698245855981138887884519717379122942340308801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F00AtanP3 * (q11EdgeS005G001082F00AtanDown ^ 2)) = q11EdgeS005G001082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00AtanDown ^ 2) 3 q11EdgeS005G001082F00AtanP3 q11EdgeS005G001082F00AtanP4 q11EdgeS005G001082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0c60a55b777a9901 : q11EdgeS005G001082F00AtanP5 = N3.frac (835006610447794397423394046651658781223585439707534192474137163343850917991405181664270971887785704986001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanP5_exact : (q11EdgeS005G001082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G001082F00AtanP5 = N3.frac (835006610447794397423394046651658781223585439707534192474137163343850917991405181664270971887785704986001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c60a55b777a9901
  have hBridge2 : q11EdgeS005G001082F00AtanP4 = N3.frac (865669130375303817718308235335175700018698245855981138887884519717379122942340308801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cbcf1db99c70a4c0
  have hBridge3 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge10 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (865669130375303817718308235335175700018698245855981138887884519717379122942340308801 : Int) * (964579400083013317201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (835006610447794397423394046651658781223585439707534192474137163343850917991405181664270971887785704986001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F00AtanP4 * (q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (835006610447794397423394046651658781223585439707534192474137163343850917991405181664270971887785704986001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (835006610447794397423394046651658781223585439707534192474137163343850917991405181664270971887785704986001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (835006610447794397423394046651658781223585439707534192474137163343850917991405181664270971887785704986001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F00AtanP4 * (q11EdgeS005G001082F00AtanDown ^ 2)) = q11EdgeS005G001082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00AtanDown ^ 2) 4 q11EdgeS005G001082F00AtanP4 q11EdgeS005G001082F00AtanP5 q11EdgeS005G001082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1dffe446d5b983f9 : q11EdgeS005G001082F00AtanP6 = N3.frac (805430175371083919808053572446967903290086451640360067865154337125322647495044261374689051638148357921711161484916308277503201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanP6_exact : (q11EdgeS005G001082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G001082F00AtanP6 = N3.frac (805430175371083919808053572446967903290086451640360067865154337125322647495044261374689051638148357921711161484916308277503201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1dffe446d5b983f9
  have hBridge2 : q11EdgeS005G001082F00AtanP5 = N3.frac (835006610447794397423394046651658781223585439707534192474137163343850917991405181664270971887785704986001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c60a55b777a9901
  have hBridge3 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31057678601 : Int) * (31057678601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (964579400083013317201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F00AtanDown ^ 2) = (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanDown) := pow_two q11EdgeS005G001082F00AtanDown
  have hBridge10 : (q11EdgeS005G001082F00AtanDown ^ 2) = N3.frac (964579400083013317201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (835006610447794397423394046651658781223585439707534192474137163343850917991405181664270971887785704986001 : Int) * (964579400083013317201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (805430175371083919808053572446967903290086451640360067865154337125322647495044261374689051638148357921711161484916308277503201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F00AtanP5 * (q11EdgeS005G001082F00AtanDown ^ 2)) = N3.frac (805430175371083919808053572446967903290086451640360067865154337125322647495044261374689051638148357921711161484916308277503201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805430175371083919808053572446967903290086451640360067865154337125322647495044261374689051638148357921711161484916308277503201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (805430175371083919808053572446967903290086451640360067865154337125322647495044261374689051638148357921711161484916308277503201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F00AtanP5 * (q11EdgeS005G001082F00AtanDown ^ 2)) = q11EdgeS005G001082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F00AtanDown ^ 2) 5 q11EdgeS005G001082F00AtanP5 q11EdgeS005G001082F00AtanP6 q11EdgeS005G001082F00AtanP5_exact hBridge19
def q11EdgeS005G001082F00AtanSeries : QI := ⟨((4366143808893639725525017582426828157970958779156394779998482760093242994011846332253761682463372771268839328113730737522876256087642356488848100650349920555599 : Rat) / (45045 * 2 ^ 520)), ((4366143809034258889147353957738411983899448608667463625258236629091630986595927847684115373018881551382942923799116494095282751199303688993553924686340205014449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G001082F00AtanShifted : QI := ⟨((7252866349052184029078385522961942446146334176437451571956592004949675497463175693430099039827357654248123434275816792264231814336588560843384165824973906932739769067415538463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1450573269813118903513449107396417486330748648532469782240967920443858622225697278553608997245096135810028776691134873474874001327190453107432763188392492235720902623148532781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G001082F00AtanPositive : QI := ⟨((3181701325878980482481144618176662205055137914253915529336588544890664808611243051968112192294881334487306588508435745407171841764755965973987991207330496592976081323280669651 : Rat) / (859165191650390625 * 2 ^ 520)), ((15908506629408312900968308044869796866050470702441274587836989642204946583442663389016452081302053979900911842376446478525428246466406506263024701814195740975788742427362194657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G001082F00AtanValue : QI := ⟨((296568366613 : Rat) / 274877906944), ((593136733227 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ecd5364b31630052 : q11EdgeS005G001082F00AtanSeries.lo = N3.frac (4366143808893639725525017582426828157970958779156394779998482760093242994011846332253761682463372771268839328113730737522876256087642356488848100650349920555599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_924ace1550542ba3 : q11EdgeS005G001082F00AtanSeries.hi = N3.frac (4366143809034258889147353957738411983899448608667463625258236629091630986595927847684115373018881551382942923799116494095282751199303688993553924686340205014449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanSeries_exact : atser q11EdgeS005G001082F00AtanRatio = q11EdgeS005G001082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082F00AtanRatio q11EdgeS005G001082F00AtanDown q11EdgeS005G001082F00AtanUp q11EdgeS005G001082F00AtanH0 q11EdgeS005G001082F00AtanP6 q11EdgeS005G001082F00AtanSeries
    q11EdgeS005G001082F00AtanDown_exact q11EdgeS005G001082F00AtanUp_exact q11EdgeS005G001082F00AtanH0_exact q11EdgeS005G001082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F00AtanDown = N3.frac (31057678601) (1099511627776) := by simp only [q11EdgeS005G001082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082F00AtanUp = N3.frac (15528839301) (549755813888) := by simp only [q11EdgeS005G001082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082F00AtanH0 = N3.frac (8945117286040530421373703853614758783444939787506264020747849382240478040761432339764486814016425746065936550925353544840853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e91fc1487b7aaf1
  have hBridge7 : q11EdgeS005G001082F00AtanP6 = N3.frac (805430175371083919808053572446967903290086451640360067865154337125322647495044261374689051638148357921711161484916308277503201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1dffe446d5b983f9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (31057678601 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G001082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31057678601 : Int) * (8945117286040530421373703853614758783444939787506264020747849382240478040761432339764486814016425746065936550925353544840853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (277814577718096177686587595198522330366374699500166783230636701775581164282566742924812863503424612756097497552698099537963254168686653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanH0) = N3.frac (277814577718096177686587595198522330366374699500166783230636701775581164282566742924812863503424612756097497552698099537963254168686653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31057678601 : Int) * (805430175371083919808053572446967903290086451640360067865154337125322647495044261374689051638148357921711161484916308277503201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25014791522222190290397785464447798257346355484550832227670511609699473044327502410044531002091104251088417573352940611866130335406701801 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanP6) = N3.frac (25014791522222190290397785464447798257346355484550832227670511609699473044327502410044531002091104251088417573352940611866130335406701801) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (25014791522222190290397785464447798257346355484550832227670511609699473044327502410044531002091104251088417573352940611866130335406701801 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25014791522222190290397785464447798257346355484550832227670511609699473044327502410044531002091104251088417573352940611866130335406701801 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanP6) / (13 : Rat)) = N3.frac (25014791522222190290397785464447798257346355484550832227670511609699473044327502410044531002091104251088417573352940611866130335406701801) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((277814577718096177686587595198522330366374699500166783230636701775581164282566742924812863503424612756097497552698099537963254168686653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25014791522222190290397785464447798257346355484550832227670511609699473044327502410044531002091104251088417573352940611866130335406701801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4366143808893639725525017582426828157970958779156394779998482760093242994011846332253761682463372771268839328113730737522876256087642356488848100650349920555599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanH0) - ((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanP6) / (13 : Rat))) = N3.frac (4366143808893639725525017582426828157970958779156394779998482760093242994011846332253761682463372771268839328113730737522876256087642356488848100650349920555599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((277814577718096177686587595198522330366374699500166783230636701775581164282566742924812863503424612756097497552698099537963254168686653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25014791522222190290397785464447798257346355484550832227670511609699473044327502410044531002091104251088417573352940611866130335406701801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4366143808893639725698370087675827936683415432425018021921893003601180261349602977708979030660562362970447927958222089982918989870978234929080383874718364036529 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanH0) + ((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanP6) / (13 : Rat))) = N3.frac (4366143808893639725698370087675827936683415432425018021921893003601180261349602977708979030660562362970447927958222089982918989870978234929080383874718364036529) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((15528839301 : Int) * 1099511627776 - (31057678601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082F00AtanUp - q11EdgeS005G001082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4366143808893639725698370087675827936683415432425018021921893003601180261349602977708979030660562362970447927958222089982918989870978234929080383874718364036529 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4366143809034258889147353957738411983899448608667463625258236629091630986595927847684115373018881551382942923799116494095282751199303688993553924686340205014449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanH0) + ((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G001082F00AtanUp - q11EdgeS005G001082F00AtanDown)) = N3.frac (4366143809034258889147353957738411983899448608667463625258236629091630986595927847684115373018881551382942923799116494095282751199303688993553924686340205014449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G001082F00AtanSeries.lo = N3.frac (4366143808893639725525017582426828157970958779156394779998482760093242994011846332253761682463372771268839328113730737522876256087642356488848100650349920555599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecd5364b31630052
  have hBridge52 : q11EdgeS005G001082F00AtanSeries.hi = N3.frac (4366143809034258889147353957738411983899448608667463625258236629091630986595927847684115373018881551382942923799116494095282751199303688993553924686340205014449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_924ace1550542ba3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4366143808893639725525017582426828157970958779156394779998482760093242994011846332253761682463372771268839328113730737522876256087642356488848100650349920555599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4366143808893639725525017582426828157970958779156394779998482760093242994011846332253761682463372771268839328113730737522876256087642356488848100650349920555599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanH0) - ((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanP6) / (13 : Rat))) = q11EdgeS005G001082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4366143809034258889147353957738411983899448608667463625258236629091630986595927847684115373018881551382942923799116494095282751199303688993553924686340205014449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4366143809034258889147353957738411983899448608667463625258236629091630986595927847684115373018881551382942923799116494095282751199303688993553924686340205014449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanH0) + ((q11EdgeS005G001082F00AtanDown * q11EdgeS005G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G001082F00AtanUp - q11EdgeS005G001082F00AtanDown)) = q11EdgeS005G001082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_98551db99ca0d38f : q11EdgeS005G001082F00AtanShifted.lo = N3.frac (7252866349052184029078385522961942446146334176437451571956592004949675497463175693430099039827357654248123434275816792264231814336588560843384165824973906932739769067415538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8297c22e98721ba7 : q11EdgeS005G001082F00AtanShifted.hi = N3.frac (1450573269813118903513449107396417486330748648532469782240967920443858622225697278553608997245096135810028776691134873474874001327190453107432763188392492235720902623148532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanShifted_exact : atanS q11EdgeS005G001082F00AtanReduced = q11EdgeS005G001082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082F00AtanReduced q11EdgeS005G001082F00AtanRatio q11EdgeS005G001082F00AtanIndex q11EdgeS005G001082F00AtanSeries q11EdgeS005G001082F00AtanShifted
    q11EdgeS005G001082F00AtanIndex_exact q11EdgeS005G001082F00AtanRatio_exact q11EdgeS005G001082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082F00AtanSeries.lo = N3.frac (4366143808893639725525017582426828157970958779156394779998482760093242994011846332253761682463372771268839328113730737522876256087642356488848100650349920555599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecd5364b31630052
  have hBridge9 : q11EdgeS005G001082F00AtanSeries.hi = N3.frac (4366143809034258889147353957738411983899448608667463625258236629091630986595927847684115373018881551382942923799116494095282751199303688993553924686340205014449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_924ace1550542ba3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4366143808893639725525017582426828157970958779156394779998482760093242994011846332253761682463372771268839328113730737522876256087642356488848100650349920555599 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7252866349052184029078385522961942446146334176437451571956592004949675497463175693430099039827357654248123434275816792264231814336588560843384165824973906932739769067415538463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G001082F00AtanSeries.lo) = N3.frac (7252866349052184029078385522961942446146334176437451571956592004949675497463175693430099039827357654248123434275816792264231814336588560843384165824973906932739769067415538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4366143809034258889147353957738411983899448608667463625258236629091630986595927847684115373018881551382942923799116494095282751199303688993553924686340205014449 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1450573269813118903513449107396417486330748648532469782240967920443858622225697278553608997245096135810028776691134873474874001327190453107432763188392492235720902623148532781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G001082F00AtanSeries.hi) = N3.frac (1450573269813118903513449107396417486330748648532469782240967920443858622225697278553608997245096135810028776691134873474874001327190453107432763188392492235720902623148532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082F00AtanShifted.lo = N3.frac (7252866349052184029078385522961942446146334176437451571956592004949675497463175693430099039827357654248123434275816792264231814336588560843384165824973906932739769067415538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98551db99ca0d38f
  have hBridge21 : q11EdgeS005G001082F00AtanShifted.hi = N3.frac (1450573269813118903513449107396417486330748648532469782240967920443858622225697278553608997245096135810028776691134873474874001327190453107432763188392492235720902623148532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8297c22e98721ba7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7252866349052184029078385522961942446146334176437451571956592004949675497463175693430099039827357654248123434275816792264231814336588560843384165824973906932739769067415538463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7252866349052184029078385522961942446146334176437451571956592004949675497463175693430099039827357654248123434275816792264231814336588560843384165824973906932739769067415538463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G001082F00AtanSeries.lo) = q11EdgeS005G001082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1450573269813118903513449107396417486330748648532469782240967920443858622225697278553608997245096135810028776691134873474874001327190453107432763188392492235720902623148532781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1450573269813118903513449107396417486330748648532469782240967920443858622225697278553608997245096135810028776691134873474874001327190453107432763188392492235720902623148532781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G001082F00AtanSeries.hi) = q11EdgeS005G001082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_842359e724073199 : q11EdgeS005G001082F00AtanPositive.lo = N3.frac (3181701325878980482481144618176662205055137914253915529336588544890664808611243051968112192294881334487306588508435745407171841764755965973987991207330496592976081323280669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1276fec77235b3b : q11EdgeS005G001082F00AtanPositive.hi = N3.frac (15908506629408312900968308044869796866050470702441274587836989642204946583442663389016452081302053979900911842376446478525428246466406506263024701814195740975788742427362194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F00AtanPositive_exact : atanP q11EdgeS005G001082F00AtanMagnitude = q11EdgeS005G001082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082F00AtanMagnitude q11EdgeS005G001082F00AtanReduced q11EdgeS005G001082F00AtanShifted q11EdgeS005G001082F00AtanPositive
    q11EdgeS005G001082F00AtanReduced_exact q11EdgeS005G001082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F00AtanMagnitude = N3.frac (15445745391480239157741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8276051446850000000000 < (15445745391480239157741 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G001082F00AtanShifted.lo = N3.frac (7252866349052184029078385522961942446146334176437451571956592004949675497463175693430099039827357654248123434275816792264231814336588560843384165824973906932739769067415538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98551db99ca0d38f
  have hBridge24 : q11EdgeS005G001082F00AtanShifted.hi = N3.frac (1450573269813118903513449107396417486330748648532469782240967920443858622225697278553608997245096135810028776691134873474874001327190453107432763188392492235720902623148532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8297c22e98721ba7
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1450573269813118903513449107396417486330748648532469782240967920443858622225697278553608997245096135810028776691134873474874001327190453107432763188392492235720902623148532781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3181701325878980482481144618176662205055137914253915529336588544890664808611243051968112192294881334487306588508435745407171841764755965973987991207330496592976081323280669651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082F00AtanShifted.hi) = N3.frac (3181701325878980482481144618176662205055137914253915529336588544890664808611243051968112192294881334487306588508435745407171841764755965973987991207330496592976081323280669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7252866349052184029078385522961942446146334176437451571956592004949675497463175693430099039827357654248123434275816792264231814336588560843384165824973906932739769067415538463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15908506629408312900968308044869796866050470702441274587836989642204946583442663389016452081302053979900911842376446478525428246466406506263024701814195740975788742427362194657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082F00AtanShifted.lo) = N3.frac (15908506629408312900968308044869796866050470702441274587836989642204946583442663389016452081302053979900911842376446478525428246466406506263024701814195740975788742427362194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G001082F00AtanPositive.lo = N3.frac (3181701325878980482481144618176662205055137914253915529336588544890664808611243051968112192294881334487306588508435745407171841764755965973987991207330496592976081323280669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_842359e724073199
  have hBridge46 : q11EdgeS005G001082F00AtanPositive.hi = N3.frac (15908506629408312900968308044869796866050470702441274587836989642204946583442663389016452081302053979900911842376446478525428246466406506263024701814195740975788742427362194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1276fec77235b3b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3181701325878980482481144618176662205055137914253915529336588544890664808611243051968112192294881334487306588508435745407171841764755965973987991207330496592976081323280669651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3181701325878980482481144618176662205055137914253915529336588544890664808611243051968112192294881334487306588508435745407171841764755965973987991207330496592976081323280669651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082F00AtanShifted.hi) = q11EdgeS005G001082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15908506629408312900968308044869796866050470702441274587836989642204946583442663389016452081302053979900911842376446478525428246466406506263024701814195740975788742427362194657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15908506629408312900968308044869796866050470702441274587836989642204946583442663389016452081302053979900911842376446478525428246466406506263024701814195740975788742427362194657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082F00AtanShifted.lo) = q11EdgeS005G001082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G001082F00AtanValue_exact : atanI q11EdgeS005G001082F00AtanArgument = q11EdgeS005G001082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082F00AtanArgument q11EdgeS005G001082F00AtanMagnitude q11EdgeS005G001082F00AtanPositive q11EdgeS005G001082F00AtanValue
    q11EdgeS005G001082F00AtanMagnitude_exact q11EdgeS005G001082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F00AtanArgument = N3.frac (15445745391480239157741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (15445745391480239157741 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082F00AtanPositive.lo = N3.frac (3181701325878980482481144618176662205055137914253915529336588544890664808611243051968112192294881334487306588508435745407171841764755965973987991207330496592976081323280669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_842359e724073199
  have hBridge10 : q11EdgeS005G001082F00AtanPositive.hi = N3.frac (15908506629408312900968308044869796866050470702441274587836989642204946583442663389016452081302053979900911842376446478525428246466406506263024701814195740975788742427362194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1276fec77235b3b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1186273466452 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3181701325878980482481144618176662205055137914253915529336588544890664808611243051968112192294881334487306588508435745407171841764755965973987991207330496592976081323280669651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 784761067541859284314149568024765131333459905439503021683812104383513436843486772610988471211204094268911046166274491571086354177311760812954553606143947194081172486331826176 rfl
  have hInt13 : (3181701325878980482481144618176662205055137914253915529336588544890664808611243051968112192294881334487306588508435745407171841764755965973987991207330496592976081323280669651 : Int) * 1099511627776 < ((1186273466452 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2164236531111774926380733029847218944898512913840694047161685089134293500337484533883349554965202960908322767564244376401117472244876389788789116899124891205918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G001082F00AtanPositive.lo) = N3.frac (1186273466452) 1099511627776 := root129_rdn_cert (1186273466452 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1186273466454 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15908506629408312900968308044869796866050470702441274587836989642204946583442663389016452081302053979900911842376446478525428246466406506263024701814195740975788742427362194657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3923805453160338576063441947019459820230513339242740271153663999764415099486539907623211823756784489062178227498279381168687364017019310837784817332551815805000089241839992831 rfl
  have hInt17 : (15908506629408312900968308044869796866050470702441274587836989642204946583442663389016452081302053979900911842376446478525428246466406506263024701814195740975788742427362194657 : Int) * 1099511627776 ≤ (1186273466454 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10821182540107832477410971042340460560929350757158245073073821967824619586418316624848478307125250786823990841154314958692331768093921442170933535193792376194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G001082F00AtanPositive.hi) = N3.frac (1186273466454) 1099511627776 := root129_rup_cert (1186273466454 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082F00AtanValue.lo = N3.frac (296568366613) (274877906944) := by simp only [q11EdgeS005G001082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082F00AtanValue.hi = N3.frac (593136733227) (549755813888) := by simp only [q11EdgeS005G001082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1186273466452 : Int) * 274877906944 = (296568366613 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082F00AtanPositive.lo) = q11EdgeS005G001082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1186273466454 : Int) * 549755813888 = (593136733227 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082F00AtanPositive.hi) = q11EdgeS005G001082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082F00 : EV := ⟨⟨((918884780135 : Rat) / 1099511627776), ((918884780175 : Rat) / 1099511627776)⟩, ⟨((1833494608025 : Rat) / 2199023255552), ((1833494608061 : Rat) / 2199023255552)⟩, ⟨((296568366613 : Rat) / 274877906944), ((593136733227 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G001082F00AtU_exact : edge q11EdgeS005G001082F00U q11EdgeS005G001082Y = q11EdgeS005G001082F00 := by
  refine q11Edge082_exact q11EdgeS005G001082F00U q11EdgeS005G001082Y q11EdgeS005G001082F00LogArgument q11EdgeS005G001082F00AtanArgument q11EdgeS005G001082F00LogValue q11EdgeS005G001082F00AtanValue q11EdgeS005G001082F00
    q11EdgeS005G001082F00LogArgument_exact q11EdgeS005G001082F00AtanArgument_exact q11EdgeS005G001082F00LogValue_exact q11EdgeS005G001082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F00U = N3.frac (15445745391480239157741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (15445745391480239157741 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082F00LogValue.lo = N3.frac (1833494608025) (1099511627776) := by simp only [q11EdgeS005G001082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082F00LogValue.hi = N3.frac (1833494608061) (1099511627776) := by simp only [q11EdgeS005G001082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1833494608025 : Int) * (2199023255552 : Int) = (1833494608025 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.lo) = N3.frac (1833494608025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1833494608061 : Int) * (2199023255552 : Int) = (1833494608061 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.hi) = N3.frac (1833494608061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082F00AtanValue.lo = N3.frac (296568366613) (274877906944) := by simp only [q11EdgeS005G001082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082F00AtanValue.hi = N3.frac (593136733227) (549755813888) := by simp only [q11EdgeS005G001082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1833494608025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-365528647527 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.lo) - (1 : Rat)) = N3.frac (-365528647527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (15445745391480239157741 : Int) * (-365528647527 : Int) * (16739391193479017258236604579840000 : Int) = (-5645862422994164967875573342556507 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.lo) - (1 : Rat))) = N3.frac (-5645862422994164967875573342556507) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3269412342476370558249336832 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (296568366613 : Int) * (3269412342476370558249336832 : Int) = (3835023530621031068779765625 : Int) * 1522438760137358009 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082F00AtanValue.lo) = N3.frac (3835023530621031068779765625) (3269412342476370558249336832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3269412342476370558249336832 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5645862422994164967875573342556507 : Int) * 3269412342476370558249336832 + (3835023530621031068779765625 : Int) * 16739391193479017258236604579840000) * (16739391193479017258236604579840000 : Int) = (13989458053785514104276826657443493 : Int) * 16739391193479017258236604579840000 * 3269412342476370558249336832 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F00AtanValue.lo)) = N3.frac (13989458053785514104276826657443493) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1833494608061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-365528647491 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.hi) - (1 : Rat)) = N3.frac (-365528647491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (15445745391480239157741 : Int) * (-365528647491 : Int) * (16739391193479017258236604579840000 : Int) = (-5645862422438118133782284732877831 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.hi) - (1 : Rat))) = N3.frac (-5645862422438118133782284732877831) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (593136733227 : Int) * (6538824684952741116498673664 : Int) = (7670047061254993467945234375 : Int) * 1522438760137358009 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082F00AtanValue.hi) = N3.frac (7670047061254993467945234375) (6538824684952741116498673664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-5645862422438118133782284732877831 : Int) * 6538824684952741116498673664 + (7670047061254993467945234375 : Int) * 16739391193479017258236604579840000) * (16739391193479017258236604579840000 : Int) = (13989458054374665144157515267122169 : Int) * 16739391193479017258236604579840000 * 6538824684952741116498673664 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F00AtanValue.hi)) = N3.frac (13989458054374665144157515267122169) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (16739391193479017258236604579840000 : Nat) := by decide +kernel
  have hInt79 : (918884780135 : Int) * 16739391193479017258236604579840000 ≤ (13989458053785514104276826657443493 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (13989458053785514104276826657443493 : Int) * 1099511627776 < ((918884780135 : Int)+1) * 16739391193479017258236604579840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F00AtanValue.lo))) = N3.frac (918884780135) 1099511627776 := root129_rdn_cert (918884780135 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (16739391193479017258236604579840000 : Nat) := by decide +kernel
  have hInt83 : ((918884780175 : Int)-1) * 16739391193479017258236604579840000 < (13989458054374665144157515267122169 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (13989458054374665144157515267122169 : Int) * 1099511627776 ≤ (918884780175 : Int) * 16739391193479017258236604579840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F00AtanValue.hi))) = N3.frac (918884780175) 1099511627776 := root129_rup_cert (918884780175 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082F00.g.lo = N3.frac (918884780135) (1099511627776) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (918884780135 : Int) * 1099511627776 = (918884780135 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F00AtanValue.lo))) = q11EdgeS005G001082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082F00.g.hi = N3.frac (918884780175) (1099511627776) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (918884780175 : Int) * 1099511627776 = (918884780175 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F00AtanValue.hi))) = q11EdgeS005G001082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082F00.l.lo = N3.frac (1833494608025) (2199023255552) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1833494608025 : Int) * 2199023255552 = (1833494608025 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.lo) = q11EdgeS005G001082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082F00.l.hi = N3.frac (1833494608061) (2199023255552) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1833494608061 : Int) * 2199023255552 = (1833494608061 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F00LogValue.hi) = q11EdgeS005G001082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082F00.a.lo = N3.frac (296568366613) (274877906944) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (296568366613 : Int) * 274877906944 = (296568366613 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082F00AtanValue.lo = q11EdgeS005G001082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082F00.a.hi = N3.frac (593136733227) (549755813888) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (593136733227 : Int) * 549755813888 = (593136733227 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082F00AtanValue.hi = q11EdgeS005G001082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082F00_exact : edge (q11EdgeS005G001082X + frequencyEdge 0) q11EdgeS005G001082Y = q11EdgeS005G001082F00 := by
  rw [q11EdgeS005G001082F00U_exact]
  exact q11EdgeS005G001082F00AtU_exact

end Li2Lean.P0.Q11Data
end
