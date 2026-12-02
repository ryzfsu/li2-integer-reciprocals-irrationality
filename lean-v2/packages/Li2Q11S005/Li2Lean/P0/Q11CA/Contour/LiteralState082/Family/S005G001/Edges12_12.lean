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

def q11EdgeS005G001082F03U : Rat := ((38282326793540609292741 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082F03LogArgument : Rat := ((1534029572278345206448301887826623924235293081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082F03AtanArgument : Rat := ((38282326793540609292741 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082F03U_exact : q11EdgeS005G001082X + frequencyEdge 3 = q11EdgeS005G001082F03U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 2 + (7 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (38282326793540609292741 : Int) * 7612193800686790045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X + frequencyEdge 3) = N3.frac (38282326793540609292741) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082F03U = N3.frac (38282326793540609292741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (38282326793540609292741 : Int) * 7612193800686790045000 = (38282326793540609292741 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X + frequencyEdge 3) = q11EdgeS005G001082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082F03LogArgument_exact : q11EdgeS005G001082F03U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082F03LogArgument := by
  have hBridge1 : q11EdgeS005G001082F03U = N3.frac (38282326793540609292741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38282326793540609292741 : Int) * (38282326793540609292741 : Int) * (57945494459214397845373122565911102025000000 : Int) = (1465536544727437228073379387826623924235293081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F03U * q11EdgeS005G001082F03U) = N3.frac (1465536544727437228073379387826623924235293081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03U ^ 2) = (q11EdgeS005G001082F03U * q11EdgeS005G001082F03U) := pow_two q11EdgeS005G001082F03U
  have hBridge8 : (q11EdgeS005G001082F03U ^ 2) = N3.frac (1465536544727437228073379387826623924235293081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1465536544727437228073379387826623924235293081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (1534029572278345206448301887826623924235293081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082F03U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (1534029572278345206448301887826623924235293081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082F03LogArgument = N3.frac (1534029572278345206448301887826623924235293081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1534029572278345206448301887826623924235293081 : Int) * 57945494459214397845373122565911102025000000 = (1534029572278345206448301887826623924235293081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082F03U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082F03AtanArgument_exact : q11EdgeS005G001082F03U / q11EdgeS005G001082Y = q11EdgeS005G001082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G001082F03U = N3.frac (38282326793540609292741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38282326793540609292741 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (38282326793540609292741 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F03U / q11EdgeS005G001082Y) = N3.frac (38282326793540609292741) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082F03AtanArgument = N3.frac (38282326793540609292741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (38282326793540609292741 : Int) * 8276051446850000000000 = (38282326793540609292741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082F03U / q11EdgeS005G001082Y) = q11EdgeS005G001082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082F03LogK : Int := 5
def q11EdgeS005G001082F03LogDown : Rat := ((56851761345 : Rat) / 68719476736)
def q11EdgeS005G001082F03LogUp : Rat := ((909628181521 : Rat) / 1099511627776)
def q11EdgeS005G001082F03LogY : Rat := ((-11867715391 : Rat) / 125571238081)
theorem q11EdgeS005G001082F03LogK_exact : logRed q11EdgeS005G001082F03LogArgument = q11EdgeS005G001082F03LogK := by
  have hBridge1 : q11EdgeS005G001082F03LogArgument = N3.frac (1534029572278345206448301887826623924235293081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (21441848632284281814873987745326123801641321 : Int) * 1534029572278345206448301887826623924235293081 + (-567644304241666153304214331128647837501576851 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082F03LogArgument.num = (1534029572278345206448301887826623924235293081 : Int) ∧ q11EdgeS005G001082F03LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (21441848632284281814873987745326123801641321) (-567644304241666153304214331128647837501576851) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1534029572278345206448301887826623924235293081 := by decide +kernel
  have hInt6 : (1534029572278345206448301887826623924235293081 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1534029572278345206448301887826623924235293081 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 57945494459214397845373122565911102025000000 := by decide +kernel
  have hInt9 : (57945494459214397845373122565911102025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 57945494459214397845373122565911102025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1854255822694860731051939922109155264800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1534029572278345206448301887826623924235293081 : Int) * 1 * (1854255822694860731051939922109155264800000000 : Int) = (1534029572278345206448301887826623924235293081 : Int) * 57945494459214397845373122565911102025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F03LogArgument / pow2z (5 : Int)) = N3.frac (1534029572278345206448301887826623924235293081) (1854255822694860731051939922109155264800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1854255822694860731051939922109155264800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1534029572278345206448301887826623924235293081 : Int) * 3 ≤ (4 : Int) * 1854255822694860731051939922109155264800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1854255822694860731051939922109155264800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1854255822694860731051939922109155264800000000 ≤ (1534029572278345206448301887826623924235293081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 145 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1534029572278345206448301887826623924235293081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G001082F03LogDown_exact : rdn (q11EdgeS005G001082F03LogArgument / pow2z q11EdgeS005G001082F03LogK) = q11EdgeS005G001082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F03LogArgument = N3.frac (1534029572278345206448301887826623924235293081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1854255822694860731051939922109155264800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1534029572278345206448301887826623924235293081 : Int) * 1 * (1854255822694860731051939922109155264800000000 : Int) = (1534029572278345206448301887826623924235293081 : Int) * 57945494459214397845373122565911102025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F03LogArgument / pow2z q11EdgeS005G001082F03LogK) = N3.frac (1534029572278345206448301887826623924235293081) (1854255822694860731051939922109155264800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1854255822694860731051939922109155264800000000 : Nat) := by decide +kernel
  have hInt17 : (909628181520 : Int) * 1854255822694860731051939922109155264800000000 ≤ (1534029572278345206448301887826623924235293081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1534029572278345206448301887826623924235293081 : Int) * 1099511627776 < ((909628181520 : Int)+1) * 1854255822694860731051939922109155264800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082F03LogArgument / pow2z q11EdgeS005G001082F03LogK)) = N3.frac (909628181520) 1099511627776 := root129_rdn_cert (909628181520 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082F03LogDown = N3.frac (56851761345) (68719476736) := by simp only [q11EdgeS005G001082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (909628181520 : Int) * 68719476736 = (56851761345 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082F03LogArgument / pow2z q11EdgeS005G001082F03LogK)) = q11EdgeS005G001082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082F03LogUp_exact : rup (q11EdgeS005G001082F03LogArgument / pow2z q11EdgeS005G001082F03LogK) = q11EdgeS005G001082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F03LogArgument = N3.frac (1534029572278345206448301887826623924235293081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1854255822694860731051939922109155264800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1534029572278345206448301887826623924235293081 : Int) * 1 * (1854255822694860731051939922109155264800000000 : Int) = (1534029572278345206448301887826623924235293081 : Int) * 57945494459214397845373122565911102025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F03LogArgument / pow2z q11EdgeS005G001082F03LogK) = N3.frac (1534029572278345206448301887826623924235293081) (1854255822694860731051939922109155264800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1854255822694860731051939922109155264800000000 : Nat) := by decide +kernel
  have hInt17 : ((909628181521 : Int)-1) * 1854255822694860731051939922109155264800000000 < (1534029572278345206448301887826623924235293081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1534029572278345206448301887826623924235293081 : Int) * 1099511627776 ≤ (909628181521 : Int) * 1854255822694860731051939922109155264800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082F03LogArgument / pow2z q11EdgeS005G001082F03LogK)) = N3.frac (909628181521) 1099511627776 := root129_rup_cert (909628181521 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082F03LogUp = N3.frac (909628181521) (1099511627776) := by simp only [q11EdgeS005G001082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (909628181521 : Int) * 1099511627776 = (909628181521 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082F03LogArgument / pow2z q11EdgeS005G001082F03LogK)) = q11EdgeS005G001082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082F03LogY_exact : logCoordinate q11EdgeS005G001082F03LogDown = q11EdgeS005G001082F03LogY := by
  have hBridge1 : q11EdgeS005G001082F03LogDown = N3.frac (56851761345) (68719476736) := by simp only [q11EdgeS005G001082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((56851761345 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-11867715391 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082F03LogDown - (1 : Rat)) = N3.frac (-11867715391) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((56851761345 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (125571238081 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082F03LogDown + (1 : Rat)) = N3.frac (125571238081) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-11867715391 : Int) * 68719476736 * (125571238081 : Int) = (-11867715391 : Int) * 68719476736 * (125571238081 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082F03LogDown - (1 : Rat)) / (q11EdgeS005G001082F03LogDown + (1 : Rat))) = N3.frac (-11867715391) (125571238081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082F03LogDown = ((q11EdgeS005G001082F03LogDown - (1 : Rat)) / (q11EdgeS005G001082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082F03LogDown = N3.frac (-11867715391) (125571238081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-11867715391 : Int) * 125571238081 = (-11867715391 : Int) * 125571238081 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082F03LogDown = q11EdgeS005G001082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082F03LogH0 : Rat := ((483955075196133539296747432458787815468169987060231272473120335917849161344988128215629631517784150633086680510004 : Rat) / 482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495)
def q11EdgeS005G001082F03LogH1 : Rat := ((10255138068218146137164759137308960848254335568626345534735030128667756810704037516414469189 : Rat) / 30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295)
def q11EdgeS005G001082F03LogH2 : Rat := ((390622764308350831090985726623752728429845262865306141804316591551904 : Rat) / 1940645709216239190256554533812513246127411607008430920890303881418095)
def q11EdgeS005G001082F03LogH3 : Rat := ((24787029994546069715939854086295142172283588079 : Rat) / 172303436604287140114327017837091073343554953653)
def q11EdgeS005G001082F03LogH4 : Rat := ((174717078182563034734100 : Rat) / 1561045447486323271693539)
def q11EdgeS005G001082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082F03LogP1 : Rat := ((140842668601778282881 : Rat) / 15768135833195184562561)
def q11EdgeS005G001082F03LogP2 : Rat := ((19836657298870342172974634763204857660161 : Rat) / 248634107654093997278971165710088128922878721)
def q11EdgeS005G001082F03LogP3 : Rat := ((2793847750111841945127715190284914375186861832717706022003841 : Rat) / 3920496382255028667184958654166693426520023448501880648263240164481)
def q11EdgeS005G001082F03LogP4 : Rat := ((393492972792826019639346429586882492205346564925394114182545468214612639766545921 : Rat) / 61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841)
def q11EdgeS005G001082F03LogP5 : Rat := ((55420600364188553358832841973234545306582534429983050681281794679611501615140983809427849047814678401 : Rat) / 974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801)
def q11EdgeS005G001082F03LogP6 : Rat := ((7805585250805001233513889714726610627708270547386707328311207983420444701345376338002121160961992014614001901661018753281 : Rat) / 15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361)
theorem q11EdgeS005G001082F03LogH6_exact : hsum (q11EdgeS005G001082F03LogY ^ 2) 6 0 = q11EdgeS005G001082F03LogH6 := by
  have hBridge1 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge8 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082F03LogH5_exact : hsum (q11EdgeS005G001082F03LogY ^ 2) 5 1 = q11EdgeS005G001082F03LogH5 := by
  have hBridge1 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge8 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140842668601778282881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15768135833195184562561 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH6)) = q11EdgeS005G001082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 5 0 q11EdgeS005G001082F03LogH6 q11EdgeS005G001082F03LogH5 q11EdgeS005G001082F03LogH6_exact hBridge32
theorem q11EdgeS005G001082F03LogH4_exact : hsum (q11EdgeS005G001082F03LogY ^ 2) 4 2 = q11EdgeS005G001082F03LogH4 := by
  have hBridge1 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge8 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F03LogH4 = N3.frac (174717078182563034734100) (1561045447486323271693539) := by simp only [q11EdgeS005G001082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (173449494165147030188171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140842668601778282881 : Int) * (1 : Int) * (173449494165147030188171 : Int) = (140842668601778282881 : Int) * 15768135833195184562561 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH5) = N3.frac (140842668601778282881) (173449494165147030188171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (173449494165147030188171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1561045447486323271693539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 173449494165147030188171 + (140842668601778282881 : Int) * 9) * (1561045447486323271693539 : Int) = (174717078182563034734100 : Int) * 9 * 173449494165147030188171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH5)) = N3.frac (174717078182563034734100) (1561045447486323271693539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1561045447486323271693539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1561045447486323271693539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174717078182563034734100 : Int) * 1561045447486323271693539 = (174717078182563034734100 : Int) * 1561045447486323271693539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH5)) = q11EdgeS005G001082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 4 1 q11EdgeS005G001082F03LogH5 q11EdgeS005G001082F03LogH4 q11EdgeS005G001082F03LogH5_exact hBridge32
theorem q11EdgeS005G001082F03LogH3_exact : hsum (q11EdgeS005G001082F03LogY ^ 2) 3 3 = q11EdgeS005G001082F03LogH3 := by
  have hBridge1 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge8 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F03LogH3 = N3.frac (24787029994546069715939854086295142172283588079) (172303436604287140114327017837091073343554953653) := by simp only [q11EdgeS005G001082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F03LogH4 = N3.frac (174717078182563034734100) (1561045447486323271693539) := by simp only [q11EdgeS005G001082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1561045447486323271693539 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24614776657755305730618145405298724763364993379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140842668601778282881 : Int) * (174717078182563034734100 : Int) * (24614776657755305730618145405298724763364993379 : Int) = (24607619541537712188815525856631058416942100 : Int) * 15768135833195184562561 * 1561045447486323271693539 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH4) = N3.frac (24607619541537712188815525856631058416942100) (24614776657755305730618145405298724763364993379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24614776657755305730618145405298724763364993379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (172303436604287140114327017837091073343554953653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24614776657755305730618145405298724763364993379 + (24607619541537712188815525856631058416942100 : Int) * 7) * (172303436604287140114327017837091073343554953653 : Int) = (24787029994546069715939854086295142172283588079 : Int) * 7 * 24614776657755305730618145405298724763364993379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH4)) = N3.frac (24787029994546069715939854086295142172283588079) (172303436604287140114327017837091073343554953653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172303436604287140114327017837091073343554953653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (172303436604287140114327017837091073343554953653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24787029994546069715939854086295142172283588079 : Int) * 172303436604287140114327017837091073343554953653 = (24787029994546069715939854086295142172283588079 : Int) * 172303436604287140114327017837091073343554953653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH4)) = q11EdgeS005G001082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 3 2 q11EdgeS005G001082F03LogH4 q11EdgeS005G001082F03LogH3 q11EdgeS005G001082F03LogH4_exact hBridge32
theorem q11EdgeS005G001082F03LogH2_exact : hsum (q11EdgeS005G001082F03LogY ^ 2) 2 4 = q11EdgeS005G001082F03LogH2 := by
  have hBridge1 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge8 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F03LogH2 = N3.frac (390622764308350831090985726623752728429845262865306141804316591551904) (1940645709216239190256554533812513246127411607008430920890303881418095) := by simp only [q11EdgeS005G001082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F03LogH3 = N3.frac (24787029994546069715939854086295142172283588079) (172303436604287140114327017837091073343554953653) := by simp only [q11EdgeS005G001082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (172303436604287140114327017837091073343554953653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (388129141843247838051310906762502649225482321401686184178060776283619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140842668601778282881 : Int) * (24787029994546069715939854086295142172283588079 : Int) * (388129141843247838051310906762502649225482321401686184178060776283619 : Int) = (498724493020598607934963972250015840872588292723991525251163053657 : Int) * 15768135833195184562561 * 172303436604287140114327017837091073343554953653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH3) = N3.frac (498724493020598607934963972250015840872588292723991525251163053657) (388129141843247838051310906762502649225482321401686184178060776283619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (388129141843247838051310906762502649225482321401686184178060776283619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1940645709216239190256554533812513246127411607008430920890303881418095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 388129141843247838051310906762502649225482321401686184178060776283619 + (498724493020598607934963972250015840872588292723991525251163053657 : Int) * 5) * (1940645709216239190256554533812513246127411607008430920890303881418095 : Int) = (390622764308350831090985726623752728429845262865306141804316591551904 : Int) * 5 * 388129141843247838051310906762502649225482321401686184178060776283619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH3)) = N3.frac (390622764308350831090985726623752728429845262865306141804316591551904) (1940645709216239190256554533812513246127411607008430920890303881418095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1940645709216239190256554533812513246127411607008430920890303881418095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1940645709216239190256554533812513246127411607008430920890303881418095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (390622764308350831090985726623752728429845262865306141804316591551904 : Int) * 1940645709216239190256554533812513246127411607008430920890303881418095 = (390622764308350831090985726623752728429845262865306141804316591551904 : Int) * 1940645709216239190256554533812513246127411607008430920890303881418095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH3)) = q11EdgeS005G001082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 2 3 q11EdgeS005G001082F03LogH3 q11EdgeS005G001082F03LogH2 q11EdgeS005G001082F03LogH3_exact hBridge32
theorem q11EdgeS005G001082F03LogH1_exact : hsum (q11EdgeS005G001082F03LogY ^ 2) 1 5 = q11EdgeS005G001082F03LogH1 := by
  have hBridge1 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge8 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F03LogH1 = N3.frac (10255138068218146137164759137308960848254335568626345534735030128667756810704037516414469189) (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295) := by simp only [q11EdgeS005G001082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F03LogH2 = N3.frac (390622764308350831090985726623752728429845262865306141804316591551904) (1940645709216239190256554533812513246127411607008430920890303881418095) := by simp only [q11EdgeS005G001082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1940645709216239190256554533812513246127411607008430920890303881418095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140842668601778282881 : Int) * (390622764308350831090985726623752728429845262865306141804316591551904 : Int) * (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 : Int) = (55016352541791602090580717230470624889660860111962035208122286674221149417675420106155424 : Int) * 15768135833195184562561 * 1940645709216239190256554533812513246127411607008430920890303881418095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH2) = N3.frac (55016352541791602090580717230470624889660860111962035208122286674221149417675420106155424) (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 + (55016352541791602090580717230470624889660860111962035208122286674221149417675420106155424 : Int) * 3) * (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 : Int) = (10255138068218146137164759137308960848254335568626345534735030128667756810704037516414469189 : Int) * 3 * 30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH2)) = N3.frac (10255138068218146137164759137308960848254335568626345534735030128667756810704037516414469189) (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10255138068218146137164759137308960848254335568626345534735030128667756810704037516414469189 : Int) * 30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 = (10255138068218146137164759137308960848254335568626345534735030128667756810704037516414469189 : Int) * 30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH2)) = q11EdgeS005G001082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 1 4 q11EdgeS005G001082F03LogH2 q11EdgeS005G001082F03LogH1 q11EdgeS005G001082F03LogH2_exact hBridge32
theorem q11EdgeS005G001082F03LogH0_exact : hsum (q11EdgeS005G001082F03LogY ^ 2) 0 6 = q11EdgeS005G001082F03LogH0 := by
  have hBridge1 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge8 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F03LogH0 = N3.frac (483955075196133539296747432458787815468169987060231272473120335917849161344988128215629631517784150633086680510004) (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495) := by simp only [q11EdgeS005G001082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F03LogH1 = N3.frac (10255138068218146137164759137308960848254335568626345534735030128667756810704037516414469189) (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295) := by simp only [q11EdgeS005G001082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140842668601778282881 : Int) * (10255138068218146137164759137308960848254335568626345534735030128667756810704037516414469189 : Int) * (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 : Int) = (1444361012407529085372070054224104237611425126489582865053493268172978326944210787879476291704259372459500653509 : Int) * 15768135833195184562561 * 30600365147029063605222535260235470670094024125543150498580723525980606983859086288924941295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH1) = N3.frac (1444361012407529085372070054224104237611425126489582865053493268172978326944210787879476291704259372459500653509) (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 + (1444361012407529085372070054224104237611425126489582865053493268172978326944210787879476291704259372459500653509 : Int) * 1) * (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 : Int) = (483955075196133539296747432458787815468169987060231272473120335917849161344988128215629631517784150633086680510004 : Int) * 1 * 482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH1)) = N3.frac (483955075196133539296747432458787815468169987060231272473120335917849161344988128215629631517784150633086680510004) (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (483955075196133539296747432458787815468169987060231272473120335917849161344988128215629631517784150633086680510004 : Int) * 482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 = (483955075196133539296747432458787815468169987060231272473120335917849161344988128215629631517784150633086680510004 : Int) * 482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082F03LogY ^ 2) * q11EdgeS005G001082F03LogH1)) = q11EdgeS005G001082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 0 5 q11EdgeS005G001082F03LogH1 q11EdgeS005G001082F03LogH0 q11EdgeS005G001082F03LogH1_exact hBridge32
theorem q11EdgeS005G001082F03LogP0_exact : (q11EdgeS005G001082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082F03LogP0 := by
  have hBridge1 : q11EdgeS005G001082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082F03LogP1_exact : (q11EdgeS005G001082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082F03LogP1 := by
  have hBridge1 : q11EdgeS005G001082F03LogP1 = N3.frac (140842668601778282881) (15768135833195184562561) := by simp only [q11EdgeS005G001082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge10 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (140842668601778282881 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 1 * 15768135833195184562561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F03LogP0 * (q11EdgeS005G001082F03LogY ^ 2)) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (140842668601778282881 : Int) * 15768135833195184562561 = (140842668601778282881 : Int) * 15768135833195184562561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F03LogP0 * (q11EdgeS005G001082F03LogY ^ 2)) = q11EdgeS005G001082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 0 q11EdgeS005G001082F03LogP0 q11EdgeS005G001082F03LogP1 q11EdgeS005G001082F03LogP0_exact hBridge19
theorem q11EdgeS005G001082F03LogP2_exact : (q11EdgeS005G001082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082F03LogP2 := by
  have hBridge1 : q11EdgeS005G001082F03LogP2 = N3.frac (19836657298870342172974634763204857660161) (248634107654093997278971165710088128922878721) := by simp only [q11EdgeS005G001082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F03LogP1 = N3.frac (140842668601778282881) (15768135833195184562561) := by simp only [q11EdgeS005G001082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge10 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge9.trans hBridge8
  have hInt11 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (248634107654093997278971165710088128922878721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (140842668601778282881 : Int) * (140842668601778282881 : Int) * (248634107654093997278971165710088128922878721 : Int) = (19836657298870342172974634763204857660161 : Int) * 15768135833195184562561 * 15768135833195184562561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F03LogP1 * (q11EdgeS005G001082F03LogY ^ 2)) = N3.frac (19836657298870342172974634763204857660161) (248634107654093997278971165710088128922878721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (248634107654093997278971165710088128922878721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (248634107654093997278971165710088128922878721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19836657298870342172974634763204857660161 : Int) * 248634107654093997278971165710088128922878721 = (19836657298870342172974634763204857660161 : Int) * 248634107654093997278971165710088128922878721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F03LogP1 * (q11EdgeS005G001082F03LogY ^ 2)) = q11EdgeS005G001082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 1 q11EdgeS005G001082F03LogP1 q11EdgeS005G001082F03LogP2 q11EdgeS005G001082F03LogP1_exact hBridge19
theorem q11EdgeS005G001082F03LogP3_exact : (q11EdgeS005G001082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082F03LogP3 := by
  have hBridge1 : q11EdgeS005G001082F03LogP3 = N3.frac (2793847750111841945127715190284914375186861832717706022003841) (3920496382255028667184958654166693426520023448501880648263240164481) := by simp only [q11EdgeS005G001082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F03LogP2 = N3.frac (19836657298870342172974634763204857660161) (248634107654093997278971165710088128922878721) := by simp only [q11EdgeS005G001082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge10 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge9.trans hBridge8
  have hInt11 : (248634107654093997278971165710088128922878721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3920496382255028667184958654166693426520023448501880648263240164481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19836657298870342172974634763204857660161 : Int) * (140842668601778282881 : Int) * (3920496382255028667184958654166693426520023448501880648263240164481 : Int) = (2793847750111841945127715190284914375186861832717706022003841 : Int) * 248634107654093997278971165710088128922878721 * 15768135833195184562561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F03LogP2 * (q11EdgeS005G001082F03LogY ^ 2)) = N3.frac (2793847750111841945127715190284914375186861832717706022003841) (3920496382255028667184958654166693426520023448501880648263240164481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3920496382255028667184958654166693426520023448501880648263240164481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3920496382255028667184958654166693426520023448501880648263240164481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2793847750111841945127715190284914375186861832717706022003841 : Int) * 3920496382255028667184958654166693426520023448501880648263240164481 = (2793847750111841945127715190284914375186861832717706022003841 : Int) * 3920496382255028667184958654166693426520023448501880648263240164481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F03LogP2 * (q11EdgeS005G001082F03LogY ^ 2)) = q11EdgeS005G001082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 2 q11EdgeS005G001082F03LogP2 q11EdgeS005G001082F03LogP3 q11EdgeS005G001082F03LogP2_exact hBridge19
theorem q11EdgeS005G001082F03LogP4_exact : (q11EdgeS005G001082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082F03LogP4 := by
  have hBridge1 : q11EdgeS005G001082F03LogP4 = N3.frac (393492972792826019639346429586882492205346564925394114182545468214612639766545921) (61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841) := by simp only [q11EdgeS005G001082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F03LogP3 = N3.frac (2793847750111841945127715190284914375186861832717706022003841) (3920496382255028667184958654166693426520023448501880648263240164481) := by simp only [q11EdgeS005G001082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge10 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge9.trans hBridge8
  have hInt11 : (3920496382255028667184958654166693426520023448501880648263240164481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2793847750111841945127715190284914375186861832717706022003841 : Int) * (140842668601778282881 : Int) * (61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841 : Int) = (393492972792826019639346429586882492205346564925394114182545468214612639766545921 : Int) * 3920496382255028667184958654166693426520023448501880648263240164481 * 15768135833195184562561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F03LogP3 * (q11EdgeS005G001082F03LogY ^ 2)) = N3.frac (393492972792826019639346429586882492205346564925394114182545468214612639766545921) (61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (393492972792826019639346429586882492205346564925394114182545468214612639766545921 : Int) * 61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841 = (393492972792826019639346429586882492205346564925394114182545468214612639766545921 : Int) * 61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F03LogP3 * (q11EdgeS005G001082F03LogY ^ 2)) = q11EdgeS005G001082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 3 q11EdgeS005G001082F03LogP3 q11EdgeS005G001082F03LogP4 q11EdgeS005G001082F03LogP3_exact hBridge19
theorem q11EdgeS005G001082F03LogP5_exact : (q11EdgeS005G001082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082F03LogP5 := by
  have hBridge1 : q11EdgeS005G001082F03LogP5 = N3.frac (55420600364188553358832841973234545306582534429983050681281794679611501615140983809427849047814678401) (974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801) := by simp only [q11EdgeS005G001082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F03LogP4 = N3.frac (393492972792826019639346429586882492205346564925394114182545468214612639766545921) (61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841) := by simp only [q11EdgeS005G001082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge10 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge9.trans hBridge8
  have hInt11 : (61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (393492972792826019639346429586882492205346564925394114182545468214612639766545921 : Int) * (140842668601778282881 : Int) * (974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801 : Int) = (55420600364188553358832841973234545306582534429983050681281794679611501615140983809427849047814678401 : Int) * 61818919488947603242873808606536304384028331566753839391072168739354761583553709674595841 * 15768135833195184562561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F03LogP4 * (q11EdgeS005G001082F03LogY ^ 2)) = N3.frac (55420600364188553358832841973234545306582534429983050681281794679611501615140983809427849047814678401) (974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55420600364188553358832841973234545306582534429983050681281794679611501615140983809427849047814678401 : Int) * 974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801 = (55420600364188553358832841973234545306582534429983050681281794679611501615140983809427849047814678401 : Int) * 974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F03LogP4 * (q11EdgeS005G001082F03LogY ^ 2)) = q11EdgeS005G001082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 4 q11EdgeS005G001082F03LogP4 q11EdgeS005G001082F03LogP5 q11EdgeS005G001082F03LogP4_exact hBridge19
theorem q11EdgeS005G001082F03LogP6_exact : (q11EdgeS005G001082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082F03LogP6 := by
  have hBridge1 : q11EdgeS005G001082F03LogP6 = N3.frac (7805585250805001233513889714726610627708270547386707328311207983420444701345376338002121160961992014614001901661018753281) (15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361) := by simp only [q11EdgeS005G001082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F03LogP5 = N3.frac (55420600364188553358832841973234545306582534429983050681281794679611501615140983809427849047814678401) (974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801) := by simp only [q11EdgeS005G001082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge10 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge9.trans hBridge8
  have hInt11 : (974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55420600364188553358832841973234545306582534429983050681281794679611501615140983809427849047814678401 : Int) * (140842668601778282881 : Int) * (15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361 : Int) = (7805585250805001233513889714726610627708270547386707328311207983420444701345376338002121160961992014614001901661018753281 : Int) * 974769119563082848911869418999118608546582953401498362844579480100355925288977610965151828739555335880054908801 * 15768135833195184562561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F03LogP5 * (q11EdgeS005G001082F03LogY ^ 2)) = N3.frac (7805585250805001233513889714726610627708270547386707328311207983420444701345376338002121160961992014614001901661018753281) (15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7805585250805001233513889714726610627708270547386707328311207983420444701345376338002121160961992014614001901661018753281 : Int) * 15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361 = (7805585250805001233513889714726610627708270547386707328311207983420444701345376338002121160961992014614001901661018753281 : Int) * 15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F03LogP5 * (q11EdgeS005G001082F03LogY ^ 2)) = q11EdgeS005G001082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03LogY ^ 2) 5 q11EdgeS005G001082F03LogP5 q11EdgeS005G001082F03LogP6 q11EdgeS005G001082F03LogP5_exact hBridge19
def q11EdgeS005G001082F03LogPositive : QI := ⟨((3602165504911 : Rat) / 1099511627776), ((1801082752457 : Rat) / 549755813888)⟩
theorem q11EdgeS005G001082F03LogPositive_exact : logPos q11EdgeS005G001082F03LogArgument q11EdgeS005G001082F03LogK = q11EdgeS005G001082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082F03LogArgument q11EdgeS005G001082F03LogK q11EdgeS005G001082F03LogDown q11EdgeS005G001082F03LogUp q11EdgeS005G001082F03LogY q11EdgeS005G001082F03LogH0 q11EdgeS005G001082F03LogP6 q11EdgeS005G001082F03LogPositive
    q11EdgeS005G001082F03LogDown_exact q11EdgeS005G001082F03LogUp_exact q11EdgeS005G001082F03LogY_exact q11EdgeS005G001082F03LogH0_exact q11EdgeS005G001082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F03LogDown = N3.frac (56851761345) (68719476736) := by simp only [q11EdgeS005G001082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082F03LogUp = N3.frac (909628181521) (1099511627776) := by simp only [q11EdgeS005G001082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082F03LogY = N3.frac (-11867715391) (125571238081) := by simp only [q11EdgeS005G001082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082F03LogH0 = N3.frac (483955075196133539296747432458787815468169987060231272473120335917849161344988128215629631517784150633086680510004) (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495) := by simp only [q11EdgeS005G001082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082F03LogP6 = N3.frac (7805585250805001233513889714726610627708270547386707328311207983420444701345376338002121160961992014614001901661018753281) (15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361) := by simp only [q11EdgeS005G001082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (56851761345 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (125571238081 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-11867715391 : Int) * 1 < (0 : Int) * 125571238081 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G001082F03LogY) = N3.frac (11867715391) (125571238081) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11867715391) (125571238081))
  have hInt18 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-11867715391 : Int) * (483955075196133539296747432458787815468169987060231272473120335917849161344988128215629631517784150633086680510004 : Int) * (60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095 : Int) = (-5743441094457716348003312820430889130834868826038977516348764844367348603710357869936909144719265654684145192125674200271564 : Int) * 125571238081 * 482510714183726010211375362404563711230558561933741689608066842649676183018043917427750155226079891260627179856495 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0) = N3.frac (-5743441094457716348003312820430889130834868826038977516348764844367348603710357869936909144719265654684145192125674200271564) (60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5743441094457716348003312820430889130834868826038977516348764844367348603710357869936909144719265654684145192125674200271564 : Int) * (60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095 : Int) = (-11486882188915432696006625640861778261669737652077955032697529688734697207420715739873818289438531309368290384251348400543128 : Int) * 1 * 60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0)) = N3.frac (-11486882188915432696006625640861778261669737652077955032697529688734697207420715739873818289438531309368290384251348400543128) (60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1930066581449157736646325250808816636159658262700667701064586030268303655064476140640043122102001099052318197507157742038541914745740750632866241 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11867715391 : Int) * (7805585250805001233513889714726610627708270547386707328311207983420444701345376338002121160961992014614001901661018753281 : Int) * (1930066581449157736646325250808816636159658262700667701064586030268303655064476140640043122102001099052318197507157742038541914745740750632866241 : Int) = (92634464216741108278746773979737596303717613433213221389011413022640884406220921173194991492595420997853687292445740723052555447871 : Int) * 125571238081 * 15370291883274767858074864678046358014228570905290855360811420414940709603056383523052277757544817712884123693703997111571983933999361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) = N3.frac (92634464216741108278746773979737596303717613433213221389011413022640884406220921173194991492595420997853687292445740723052555447871) (1930066581449157736646325250808816636159658262700667701064586030268303655064476140640043122102001099052318197507157742038541914745740750632866241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (125571238081 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-11867715391 : Int) * (-11867715391 : Int) * (15768135833195184562561 : Int) = (140842668601778282881 : Int) * 125571238081 * 125571238081 := by decide +kernel
  have hBridge37 : (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) = N3.frac (140842668601778282881) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G001082F03LogY ^ 2) = (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogY) := pow_two q11EdgeS005G001082F03LogY
  have hBridge39 : (q11EdgeS005G001082F03LogY ^ 2) = N3.frac (140842668601778282881) (15768135833195184562561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 15768135833195184562561 - (140842668601778282881 : Int) * 1) * (15768135833195184562561 : Int) = (15627293164593406279680 : Int) * 1 * 15768135833195184562561 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2)) = N3.frac (15627293164593406279680) (15768135833195184562561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1930066581449157736646325250808816636159658262700667701064586030268303655064476140640043122102001099052318197507157742038541914745740750632866241 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (15768135833195184562561 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1912827021187497607454047156798413817228577231404081947763086974444793152151691765477369919018653933235283510229940345228875346656139004692398080 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (15627293164593406279680 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (92634464216741108278746773979737596303717613433213221389011413022640884406220921173194991492595420997853687292445740723052555447871 : Int) * 15768135833195184562561 * (1912827021187497607454047156798413817228577231404081947763086974444793152151691765477369919018653933235283510229940345228875346656139004692398080 : Int) = (92634464216741108278746773979737596303717613433213221389011413022640884406220921173194991492595420997853687292445740723052555447871 : Int) * 1930066581449157736646325250808816636159658262700667701064586030268303655064476140640043122102001099052318197507157742038541914745740750632866241 * (15627293164593406279680 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2))) = N3.frac (92634464216741108278746773979737596303717613433213221389011413022640884406220921173194991492595420997853687292445740723052555447871) (1912827021187497607454047156798413817228577231404081947763086974444793152151691765477369919018653933235283510229940345228875346656139004692398080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1912827021187497607454047156798413817228577231404081947763086974444793152151691765477369919018653933235283510229940345228875346656139004692398080 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (956413510593748803727023578399206908614288615702040973881543487222396576075845882738684959509326966617641755114970172614437673328069502346199040 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (92634464216741108278746773979737596303717613433213221389011413022640884406220921173194991492595420997853687292445740723052555447871 : Int) * (956413510593748803727023578399206908614288615702040973881543487222396576075845882738684959509326966617641755114970172614437673328069502346199040 : Int) = (92634464216741108278746773979737596303717613433213221389011413022640884406220921173194991492595420997853687292445740723052555447871 : Int) * 1 * 1912827021187497607454047156798413817228577231404081947763086974444793152151691765477369919018653933235283510229940345228875346656139004692398080 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2)))) = N3.frac (92634464216741108278746773979737596303717613433213221389011413022640884406220921173194991492595420997853687292445740723052555447871) (956413510593748803727023578399206908614288615702040973881543487222396576075845882738684959509326966617641755114970172614437673328069502346199040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G001082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G001082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G001082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G001082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((909628181521 : Int) * 68719476736 - (56851761345 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G001082F03LogUp - q11EdgeS005G001082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (909628181520 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (56851761345 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (909628181520 : Int) = (1 : Int) * 1099511627776 * (56851761345 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082F03LogUp - q11EdgeS005G001082F03LogDown) / q11EdgeS005G001082F03LogDown) = N3.frac (1) (909628181520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (956413510593748803727023578399206908614288615702040973881543487222396576075845882738684959509326966617641755114970172614437673328069502346199040 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-11486882188915432696006625640861778261669737652077955032697529688734697207420715739873818289438531309368290384251348400543128 : Int) * 956413510593748803727023578399206908614288615702040973881543487222396576075845882738684959509326966617641755114970172614437673328069502346199040 - (92634464216741108278746773979737596303717613433213221389011413022640884406220921173194991492595420997853687292445740723052555447871 : Int) * 60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095) * (31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320 : Int) = (-5983629183780653136294258884120568997262983942789948469327786026364042554178215356855543123494791263814692774910044719862999656042754336925447711 : Int) * 60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095 * 956413510593748803727023578399206908614288615702040973881543487222396576075845882738684959509326966617641755114970172614437673328069502346199040 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2))))) = N3.frac (-5983629183780653136294258884120568997262983942789948469327786026364042554178215356855543123494791263814692774910044719862999656042754336925447711) (31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G001082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5983629183780653136294258884120568997262983942789948469327786026364042554178215356855543123494791263814692774910044719862999656042754336925447711 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320) * (601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000 : Int) = (1972211837551236106724715085031507426378235259685362367858658120650475872840168137590687401233767337284239138675009502337895718153346281924507842800962195770269 : Int) * 31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2))))) + ((q11EdgeS005G001082F03LogK : Rat) * L2.lo)) = N3.frac (1972211837551236106724715085031507426378235259685362367858658120650475872840168137590687401233767337284239138675009502337895718153346281924507842800962195770269) (601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (956413510593748803727023578399206908614288615702040973881543487222396576075845882738684959509326966617641755114970172614437673328069502346199040 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (6312329169918742104598355617434765596854304863633470427618187015667817402100582826075320732761557979676435583758803139255288643965258715484913664 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-11486882188915432696006625640861778261669737652077955032697529688734697207420715739873818289438531309368290384251348400543128 : Int) * 956413510593748803727023578399206908614288615702040973881543487222396576075845882738684959509326966617641755114970172614437673328069502346199040 + (92634464216741108278746773979737596303717613433213221389011413022640884406220921173194991492595420997853687292445740723052555447871 : Int) * 60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095) * (6312329169918742104598355617434765596854304863633470427618187015667817402100582826075320732761557979676435583758803139255288643965258715484913664 : Int) = (-1196725836754907852331190794194834342036064252286780621368238790750473560183744211696946508539472078875236295424837275300339647431006573653177645 : Int) * 60589467767398002403924852766961126423865402663194861452929765076524452855314121874233919858078784405814806823139541059186095 * 956413510593748803727023578399206908614288615702040973881543487222396576075845882738684959509326966617641755114970172614437673328069502346199040 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2))))) = N3.frac (-1196725836754907852331190794194834342036064252286780621368238790750473560183744211696946508539472078875236295424837275300339647431006573653177645) (6312329169918742104598355617434765596854304863633470427618187015667817402100582826075320732761557979676435583758803139255288643965258715484913664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6312329169918742104598355617434765596854304863633470427618187015667817402100582826075320732761557979676435583758803139255288643965258715484913664 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (909628181520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1196725836754907852331190794194834342036064252286780621368238790750473560183744211696946508539472078875236295424837275300339647431006573653177645 : Int) * 909628181520 + (1 : Int) * 6312329169918742104598355617434765596854304863633470427618187015667817402100582826075320732761557979676435583758803139255288643965258715484913664) * (31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320 : Int) = (-5983629183739841957316884563595426826890226175128059995061954856043623216333569663503683479596454672930270365068931791496639305835879071145495009 : Int) * 6312329169918742104598355617434765596854304863633470427618187015667817402100582826075320732761557979676435583758803139255288643965258715484913664 * 909628181520 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2))))) + ((q11EdgeS005G001082F03LogUp - q11EdgeS005G001082F03LogDown) / q11EdgeS005G001082F03LogDown)) = N3.frac (-5983629183739841957316884563595426826890226175128059995061954856043623216333569663503683479596454672930270365068931791496639305835879071145495009) (31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G001082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5983629183739841957316884563595426826890226175128059995061954856043623216333569663503683479596454672930270365068931791496639305835879071145495009 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320) * (601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000 : Int) = (1972211837552014518191984649655780931073893307515901262782577584607523451623872902314342245116344301882633636129846383553148999552135598946093973288387646436451 : Int) * 31561645849593710522991778087173827984271524318167352138090935078339087010502914130376603663807789898382177918794015696276443219826293577424568320 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2))))) + ((q11EdgeS005G001082F03LogUp - q11EdgeS005G001082F03LogDown) / q11EdgeS005G001082F03LogDown)) + ((q11EdgeS005G001082F03LogK : Rat) * L2.hi)) = N3.frac (1972211837552014518191984649655780931073893307515901262782577584607523451623872902314342245116344301882633636129846383553148999552135598946093973288387646436451) (601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3602165504911 : Int) * 601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000 ≤ (1972211837551236106724715085031507426378235259685362367858658120650475872840168137590687401233767337284239138675009502337895718153346281924507842800962195770269 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1972211837551236106724715085031507426378235259685362367858658120650475872840168137590687401233767337284239138675009502337895718153346281924507842800962195770269 : Int) * 1099511627776 < ((3602165504911 : Int)+1) * 601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2))))) + ((q11EdgeS005G001082F03LogK : Rat) * L2.lo))) = N3.frac (3602165504911) 1099511627776 := root129_rdn_cert (3602165504911 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3602165504914 : Int)-1) * 601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000 < (1972211837552014518191984649655780931073893307515901262782577584607523451623872902314342245116344301882633636129846383553148999552135598946093973288387646436451 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1972211837552014518191984649655780931073893307515901262782577584607523451623872902314342245116344301882633636129846383553148999552135598946093973288387646436451 : Int) * 1099511627776 ≤ (3602165504914 : Int) * 601990620605348787746272622817493972478323446620318453561609937254697551927622110946209023739009664504664953590278924870995392223859664486400000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2))))) + ((q11EdgeS005G001082F03LogUp - q11EdgeS005G001082F03LogDown) / q11EdgeS005G001082F03LogDown)) + ((q11EdgeS005G001082F03LogK : Rat) * L2.hi))) = N3.frac (3602165504914) 1099511627776 := root129_rup_cert (3602165504914 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G001082F03LogPositive.lo = N3.frac (3602165504911) (1099511627776) := by simp only [q11EdgeS005G001082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G001082F03LogPositive.hi = N3.frac (1801082752457) (549755813888) := by simp only [q11EdgeS005G001082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3602165504911 : Int) * 1099511627776 = (3602165504911 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2))))) + ((q11EdgeS005G001082F03LogK : Rat) * L2.lo))) = q11EdgeS005G001082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3602165504914 : Int) * 549755813888 = (1801082752457 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G001082F03LogY * q11EdgeS005G001082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082F03LogY) * q11EdgeS005G001082F03LogP6) / ((1 : Rat) - (q11EdgeS005G001082F03LogY ^ 2))))) + ((q11EdgeS005G001082F03LogUp - q11EdgeS005G001082F03LogDown) / q11EdgeS005G001082F03LogDown)) + ((q11EdgeS005G001082F03LogK : Rat) * L2.hi))) = q11EdgeS005G001082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G001082F03LogValue : QI := ⟨((3602165504911 : Rat) / 1099511627776), ((1801082752457 : Rat) / 549755813888)⟩
theorem q11EdgeS005G001082F03LogValue_exact : logI q11EdgeS005G001082F03LogArgument = q11EdgeS005G001082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082F03LogArgument q11EdgeS005G001082F03LogK q11EdgeS005G001082F03LogPositive q11EdgeS005G001082F03LogValue q11EdgeS005G001082F03LogK_exact q11EdgeS005G001082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F03LogArgument = N3.frac (1534029572278345206448301887826623924235293081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (1534029572278345206448301887826623924235293081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082F03LogPositive.lo = N3.frac (3602165504911) (1099511627776) := by simp only [q11EdgeS005G001082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082F03LogPositive.hi = N3.frac (1801082752457) (549755813888) := by simp only [q11EdgeS005G001082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082F03LogValue.lo = N3.frac (3602165504911) (1099511627776) := by simp only [q11EdgeS005G001082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082F03LogValue.hi = N3.frac (1801082752457) (549755813888) := by simp only [q11EdgeS005G001082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3602165504911 : Int) * 1099511627776 = (3602165504911 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082F03LogPositive.lo = q11EdgeS005G001082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1801082752457 : Int) * 549755813888 = (1801082752457 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082F03LogPositive.hi = q11EdgeS005G001082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082F03AtanMagnitude : Rat := ((38282326793540609292741 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082F03AtanReduced : Rat := ((8276051446850000000000 : Rat) / 38282326793540609292741)
def q11EdgeS005G001082F03AtanRatio : Rat := ((-5178121006140609292741 : Rat) / 161405358621012437170964)
def q11EdgeS005G001082F03AtanDown : Rat := ((-17636974091 : Rat) / 549755813888)
def q11EdgeS005G001082F03AtanUp : Rat := ((-35273948181 : Rat) / 1099511627776)
def q11EdgeS005G001082F03AtanIndex : Nat := 1
theorem q11EdgeS005G001082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082F03AtanArgument = q11EdgeS005G001082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082F03AtanArgument = N3.frac (38282326793540609292741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (38282326793540609292741 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082F03AtanMagnitude = N3.frac (38282326793540609292741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (38282326793540609292741 : Int) * 8276051446850000000000 = (38282326793540609292741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082F03AtanArgument = q11EdgeS005G001082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082F03AtanMagnitude = q11EdgeS005G001082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G001082F03AtanMagnitude = N3.frac (38282326793540609292741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8276051446850000000000 < (38282326793540609292741 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38282326793540609292741 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (38282326793540609292741 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8276051446850000000000 * (38282326793540609292741 : Int) = (8276051446850000000000 : Int) * 1 * (38282326793540609292741 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G001082F03AtanMagnitude) = N3.frac (8276051446850000000000) (38282326793540609292741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G001082F03AtanReduced = N3.frac (8276051446850000000000) (38282326793540609292741) := by simp only [q11EdgeS005G001082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (38282326793540609292741 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (38282326793540609292741 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8276051446850000000000 : Int) * 38282326793540609292741 = (8276051446850000000000 : Int) * 38282326793540609292741 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G001082F03AtanMagnitude) = q11EdgeS005G001082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G001082F03AtanIndex_exact : atIdx q11EdgeS005G001082F03AtanReduced = q11EdgeS005G001082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G001082F03AtanReduced = N3.frac (8276051446850000000000) (38282326793540609292741) := by simp only [q11EdgeS005G001082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (38282326793540609292741 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 38282326793540609292741 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (38282326793540609292741 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8276051446850000000000 : Int) * 8 < (3 : Int) * 38282326793540609292741 := by decide +kernel
  have hBridge25 : q11EdgeS005G001082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G001082F03AtanIndex]
theorem q11EdgeS005G001082F03AtanRatio_exact : (q11EdgeS005G001082F03AtanReduced - (q11EdgeS005G001082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082F03AtanReduced * ((q11EdgeS005G001082F03AtanIndex : Rat) / 4)) = q11EdgeS005G001082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G001082F03AtanReduced = N3.frac (8276051446850000000000) (38282326793540609292741) := by simp only [q11EdgeS005G001082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G001082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G001082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (38282326793540609292741 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (153129307174162437170964 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8276051446850000000000 : Int) * 4 - (1 : Int) * 38282326793540609292741) * (153129307174162437170964 : Int) = (-5178121006140609292741 : Int) * 38282326793540609292741 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082F03AtanReduced - ((q11EdgeS005G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5178121006140609292741) (153129307174162437170964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (38282326793540609292741 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38282326793540609292741 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8276051446850000000000 : Int) * (1 : Int) * (38282326793540609292741 : Int) = (2069012861712500000000 : Int) * 38282326793540609292741 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F03AtanReduced * ((q11EdgeS005G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2069012861712500000000) (38282326793540609292741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (38282326793540609292741 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38282326793540609292741 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 38282326793540609292741 + (2069012861712500000000 : Int) * 1) * (38282326793540609292741 : Int) = (40351339655253109292741 : Int) * 1 * 38282326793540609292741 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082F03AtanReduced * ((q11EdgeS005G001082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (40351339655253109292741) (38282326793540609292741) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (153129307174162437170964 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (38282326793540609292741 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (161405358621012437170964 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40351339655253109292741 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-5178121006140609292741 : Int) * 38282326793540609292741 * (161405358621012437170964 : Int) = (-5178121006140609292741 : Int) * 153129307174162437170964 * (40351339655253109292741 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082F03AtanReduced - ((q11EdgeS005G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082F03AtanReduced * ((q11EdgeS005G001082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5178121006140609292741) (161405358621012437170964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082F03AtanRatio = N3.frac (-5178121006140609292741) (161405358621012437170964) := by simp only [q11EdgeS005G001082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (161405358621012437170964 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (161405358621012437170964 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-5178121006140609292741 : Int) * 161405358621012437170964 = (-5178121006140609292741 : Int) * 161405358621012437170964 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082F03AtanReduced - ((q11EdgeS005G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082F03AtanReduced * ((q11EdgeS005G001082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082F03AtanDown_exact : rdn q11EdgeS005G001082F03AtanRatio = q11EdgeS005G001082F03AtanDown := by
  have hBridge1 : q11EdgeS005G001082F03AtanRatio = N3.frac (-5178121006140609292741) (161405358621012437170964) := by simp only [q11EdgeS005G001082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (161405358621012437170964 : Nat) := by decide +kernel
  have hInt3 : (-35273948182 : Int) * 161405358621012437170964 ≤ (-5178121006140609292741 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5178121006140609292741 : Int) * 1099511627776 < ((-35273948182 : Int)+1) * 161405358621012437170964 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082F03AtanRatio) = N3.frac (-35273948182) 1099511627776 := root129_rdn_cert (-35273948182 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-35273948182 : Int) * 549755813888 = (-17636974091 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082F03AtanRatio) = q11EdgeS005G001082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082F03AtanUp_exact : rup q11EdgeS005G001082F03AtanRatio = q11EdgeS005G001082F03AtanUp := by
  have hBridge1 : q11EdgeS005G001082F03AtanRatio = N3.frac (-5178121006140609292741) (161405358621012437170964) := by simp only [q11EdgeS005G001082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (161405358621012437170964 : Nat) := by decide +kernel
  have hInt3 : ((-35273948181 : Int)-1) * 161405358621012437170964 < (-5178121006140609292741 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5178121006140609292741 : Int) * 1099511627776 ≤ (-35273948181 : Int) * 161405358621012437170964 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082F03AtanRatio) = N3.frac (-35273948181) 1099511627776 := root129_rup_cert (-35273948181 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082F03AtanUp = N3.frac (-35273948181) (1099511627776) := by simp only [q11EdgeS005G001082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-35273948181 : Int) * 1099511627776 = (-35273948181 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082F03AtanRatio) = q11EdgeS005G001082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082F03AtanH0 : Rat := ((794072094515551754373461823234628818419913382589646122029799639400788393523805027098287385342823277428567888980397492247 : Rat) / (315 * 2 ^ 390))
def q11EdgeS005G001082F03AtanH1 : Rat := ((875547817128854827375496980391440219944226973553359858998254285041517970141520235402229838725873 : Rat) / (315 * 2 ^ 312))
def q11EdgeS005G001082F03AtanH2 : Rat := ((1737962486489850694412465385406136946550900649442831078505405933297839047 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G001082F03AtanH3 : Rat := ((821437134315298476424544638153492932863558651789 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G001082F03AtanH4 : Rat := ((301976948931313707541405 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G001082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082F03AtanP1 : Rat := ((311062855086605276281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G001082F03AtanP2 : Rat := ((96760099814630394003563758389708341190961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G001082F03AtanP3 : Rat := ((30098472906803836305946625017811404222113851409508389984896041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G001082F03AtanP4 : Rat := ((9362516916137236808010350063602047151796851963096193926312624776686470047868103521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G001082F03AtanP5 : Rat := ((2912331242730287817518387861403143292048328367271612232202467776747689837325056610888060855483713885401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G001082F03AtanP6 : Rat := ((905918071321604575387433392368234550933187781030673610053590180218832862388051178409496768910432470349486134796109577473681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G001082F03AtanH6_exact : hsum (-q11EdgeS005G001082F03AtanDown ^ 2) 6 0 = q11EdgeS005G001082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge8 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (-311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082F03AtanH5_exact : hsum (-q11EdgeS005G001082F03AtanDown ^ 2) 5 1 = q11EdgeS005G001082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge8 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (-311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-311062855086605276281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH6)) = q11EdgeS005G001082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F03AtanDown ^ 2) 5 0 q11EdgeS005G001082F03AtanH6 q11EdgeS005G001082F03AtanH5 q11EdgeS005G001082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_24cb44d885ad2952 : q11EdgeS005G001082F03AtanH4 = N3.frac (301976948931313707541405) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanH4_exact : hsum (-q11EdgeS005G001082F03AtanDown ^ 2) 4 2 = q11EdgeS005G001082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge8 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (-311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F03AtanH4 = N3.frac (301976948931313707541405) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_24cb44d885ad2952
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-311062855086605276281 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-28278441371509570571 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH5) = N3.frac (-28278441371509570571) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-28278441371509570571 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301976948931313707541405 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH5)) = N3.frac (301976948931313707541405) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301976948931313707541405 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301976948931313707541405 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH5)) = q11EdgeS005G001082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F03AtanDown ^ 2) 4 1 q11EdgeS005G001082F03AtanH5 q11EdgeS005G001082F03AtanH4 q11EdgeS005G001082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a465c4229336f88 : q11EdgeS005G001082F03AtanH3 = N3.frac (821437134315298476424544638153492932863558651789) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanH3_exact : hsum (-q11EdgeS005G001082F03AtanDown ^ 2) 3 3 = q11EdgeS005G001082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge8 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (-311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F03AtanH3 = N3.frac (821437134315298476424544638153492932863558651789) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a465c4229336f88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F03AtanH4 = N3.frac (301976948931313707541405) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_24cb44d885ad2952
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-311062855086605276281 : Int) * (301976948931313707541405 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-93933811904916437861154321345180813271914805 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH4) = N3.frac (-93933811904916437861154321345180813271914805) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-93933811904916437861154321345180813271914805 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821437134315298476424544638153492932863558651789 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH4)) = N3.frac (821437134315298476424544638153492932863558651789) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821437134315298476424544638153492932863558651789 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821437134315298476424544638153492932863558651789 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH4)) = q11EdgeS005G001082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F03AtanDown ^ 2) 3 2 q11EdgeS005G001082F03AtanH4 q11EdgeS005G001082F03AtanH3 q11EdgeS005G001082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_193bd2f378e4bdca : q11EdgeS005G001082F03AtanH2 = N3.frac (1737962486489850694412465385406136946550900649442831078505405933297839047) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanH2_exact : hsum (-q11EdgeS005G001082F03AtanDown ^ 2) 2 4 = q11EdgeS005G001082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge8 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (-311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F03AtanH2 = N3.frac (1737962486489850694412465385406136946550900649442831078505405933297839047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_193bd2f378e4bdca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F03AtanH3 = N3.frac (821437134315298476424544638153492932863558651789) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a465c4229336f88
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-311062855086605276281 : Int) * (821437134315298476424544638153492932863558651789 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-255518580274276004218618377534693493355762308821266679110034219916709 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH3) = N3.frac (-255518580274276004218618377534693493355762308821266679110034219916709) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-255518580274276004218618377534693493355762308821266679110034219916709 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1737962486489850694412465385406136946550900649442831078505405933297839047 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH3)) = N3.frac (1737962486489850694412465385406136946550900649442831078505405933297839047) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1737962486489850694412465385406136946550900649442831078505405933297839047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1737962486489850694412465385406136946550900649442831078505405933297839047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH3)) = q11EdgeS005G001082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F03AtanDown ^ 2) 2 3 q11EdgeS005G001082F03AtanH3 q11EdgeS005G001082F03AtanH2 q11EdgeS005G001082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b5380216dc35282c : q11EdgeS005G001082F03AtanH1 = N3.frac (875547817128854827375496980391440219944226973553359858998254285041517970141520235402229838725873) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanH1_exact : hsum (-q11EdgeS005G001082F03AtanDown ^ 2) 1 5 = q11EdgeS005G001082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge8 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (-311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F03AtanH1 = N3.frac (875547817128854827375496980391440219944226973553359858998254285041517970141520235402229838725873) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b5380216dc35282c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F03AtanH2 = N3.frac (1737962486489850694412465385406136946550900649442831078505405933297839047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_193bd2f378e4bdca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-311062855086605276281 : Int) * (1737962486489850694412465385406136946550900649442831078505405933297839047 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-540615573080948606836141279665139560788553194486003675336999416814339260695615193125704744207 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH2) = N3.frac (-540615573080948606836141279665139560788553194486003675336999416814339260695615193125704744207) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-540615573080948606836141279665139560788553194486003675336999416814339260695615193125704744207 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875547817128854827375496980391440219944226973553359858998254285041517970141520235402229838725873 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH2)) = N3.frac (875547817128854827375496980391440219944226973553359858998254285041517970141520235402229838725873) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875547817128854827375496980391440219944226973553359858998254285041517970141520235402229838725873 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875547817128854827375496980391440219944226973553359858998254285041517970141520235402229838725873 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH2)) = q11EdgeS005G001082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F03AtanDown ^ 2) 1 4 q11EdgeS005G001082F03AtanH2 q11EdgeS005G001082F03AtanH1 q11EdgeS005G001082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_815960298f192708 : q11EdgeS005G001082F03AtanH0 = N3.frac (794072094515551754373461823234628818419913382589646122029799639400788393523805027098287385342823277428567888980397492247) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanH0_exact : hsum (-q11EdgeS005G001082F03AtanDown ^ 2) 0 6 = q11EdgeS005G001082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge8 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (-311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F03AtanH0 = N3.frac (794072094515551754373461823234628818419913382589646122029799639400788393523805027098287385342823277428567888980397492247) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_815960298f192708
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F03AtanH1 = N3.frac (875547817128854827375496980391440219944226973553359858998254285041517970141520235402229838725873) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b5380216dc35282c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-311062855086605276281 : Int) * (875547817128854827375496980391440219944226973553359858998254285041517970141520235402229838725873 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-272350403760946546083625184266435890494161102937282796037955628805357389578738827824222355656621890093731304187918313 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH1) = N3.frac (-272350403760946546083625184266435890494161102937282796037955628805357389578738827824222355656621890093731304187918313) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-272350403760946546083625184266435890494161102937282796037955628805357389578738827824222355656621890093731304187918313 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794072094515551754373461823234628818419913382589646122029799639400788393523805027098287385342823277428567888980397492247 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH1)) = N3.frac (794072094515551754373461823234628818419913382589646122029799639400788393523805027098287385342823277428567888980397492247) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794072094515551754373461823234628818419913382589646122029799639400788393523805027098287385342823277428567888980397492247 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794072094515551754373461823234628818419913382589646122029799639400788393523805027098287385342823277428567888980397492247 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082F03AtanDown ^ 2)) * q11EdgeS005G001082F03AtanH1)) = q11EdgeS005G001082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F03AtanDown ^ 2) 0 5 q11EdgeS005G001082F03AtanH1 q11EdgeS005G001082F03AtanH0 q11EdgeS005G001082F03AtanH1_exact hBridge33
theorem q11EdgeS005G001082F03AtanP0_exact : (q11EdgeS005G001082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G001082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_227f6896ad2718fd : q11EdgeS005G001082F03AtanP1 = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanP1_exact : (q11EdgeS005G001082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G001082F03AtanP1 = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_227f6896ad2718fd
  have hBridge2 : q11EdgeS005G001082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge10 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (311062855086605276281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F03AtanP0 * (q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311062855086605276281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (311062855086605276281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F03AtanP0 * (q11EdgeS005G001082F03AtanDown ^ 2)) = q11EdgeS005G001082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03AtanDown ^ 2) 0 q11EdgeS005G001082F03AtanP0 q11EdgeS005G001082F03AtanP1 q11EdgeS005G001082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b798ceb5330d2e99 : q11EdgeS005G001082F03AtanP2 = N3.frac (96760099814630394003563758389708341190961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanP2_exact : (q11EdgeS005G001082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G001082F03AtanP2 = N3.frac (96760099814630394003563758389708341190961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b798ceb5330d2e99
  have hBridge2 : q11EdgeS005G001082F03AtanP1 = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_227f6896ad2718fd
  have hBridge3 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge10 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311062855086605276281 : Int) * (311062855086605276281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (96760099814630394003563758389708341190961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F03AtanP1 * (q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (96760099814630394003563758389708341190961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96760099814630394003563758389708341190961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (96760099814630394003563758389708341190961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F03AtanP1 * (q11EdgeS005G001082F03AtanDown ^ 2)) = q11EdgeS005G001082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03AtanDown ^ 2) 1 q11EdgeS005G001082F03AtanP1 q11EdgeS005G001082F03AtanP2 q11EdgeS005G001082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_94bafe26fb36c3b7 : q11EdgeS005G001082F03AtanP3 = N3.frac (30098472906803836305946625017811404222113851409508389984896041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanP3_exact : (q11EdgeS005G001082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G001082F03AtanP3 = N3.frac (30098472906803836305946625017811404222113851409508389984896041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_94bafe26fb36c3b7
  have hBridge2 : q11EdgeS005G001082F03AtanP2 = N3.frac (96760099814630394003563758389708341190961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b798ceb5330d2e99
  have hBridge3 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge10 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96760099814630394003563758389708341190961 : Int) * (311062855086605276281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (30098472906803836305946625017811404222113851409508389984896041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F03AtanP2 * (q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (30098472906803836305946625017811404222113851409508389984896041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30098472906803836305946625017811404222113851409508389984896041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (30098472906803836305946625017811404222113851409508389984896041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F03AtanP2 * (q11EdgeS005G001082F03AtanDown ^ 2)) = q11EdgeS005G001082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03AtanDown ^ 2) 2 q11EdgeS005G001082F03AtanP2 q11EdgeS005G001082F03AtanP3 q11EdgeS005G001082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d9d1518015116860 : q11EdgeS005G001082F03AtanP4 = N3.frac (9362516916137236808010350063602047151796851963096193926312624776686470047868103521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanP4_exact : (q11EdgeS005G001082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G001082F03AtanP4 = N3.frac (9362516916137236808010350063602047151796851963096193926312624776686470047868103521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d9d1518015116860
  have hBridge2 : q11EdgeS005G001082F03AtanP3 = N3.frac (30098472906803836305946625017811404222113851409508389984896041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_94bafe26fb36c3b7
  have hBridge3 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge10 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30098472906803836305946625017811404222113851409508389984896041 : Int) * (311062855086605276281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9362516916137236808010350063602047151796851963096193926312624776686470047868103521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F03AtanP3 * (q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (9362516916137236808010350063602047151796851963096193926312624776686470047868103521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9362516916137236808010350063602047151796851963096193926312624776686470047868103521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9362516916137236808010350063602047151796851963096193926312624776686470047868103521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F03AtanP3 * (q11EdgeS005G001082F03AtanDown ^ 2)) = q11EdgeS005G001082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03AtanDown ^ 2) 3 q11EdgeS005G001082F03AtanP3 q11EdgeS005G001082F03AtanP4 q11EdgeS005G001082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b0503d3186b10a83 : q11EdgeS005G001082F03AtanP5 = N3.frac (2912331242730287817518387861403143292048328367271612232202467776747689837325056610888060855483713885401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanP5_exact : (q11EdgeS005G001082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G001082F03AtanP5 = N3.frac (2912331242730287817518387861403143292048328367271612232202467776747689837325056610888060855483713885401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b0503d3186b10a83
  have hBridge2 : q11EdgeS005G001082F03AtanP4 = N3.frac (9362516916137236808010350063602047151796851963096193926312624776686470047868103521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d9d1518015116860
  have hBridge3 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge10 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9362516916137236808010350063602047151796851963096193926312624776686470047868103521 : Int) * (311062855086605276281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2912331242730287817518387861403143292048328367271612232202467776747689837325056610888060855483713885401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F03AtanP4 * (q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (2912331242730287817518387861403143292048328367271612232202467776747689837325056610888060855483713885401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2912331242730287817518387861403143292048328367271612232202467776747689837325056610888060855483713885401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2912331242730287817518387861403143292048328367271612232202467776747689837325056610888060855483713885401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F03AtanP4 * (q11EdgeS005G001082F03AtanDown ^ 2)) = q11EdgeS005G001082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03AtanDown ^ 2) 4 q11EdgeS005G001082F03AtanP4 q11EdgeS005G001082F03AtanP5 q11EdgeS005G001082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d3194b6c0a447bbb : q11EdgeS005G001082F03AtanP6 = N3.frac (905918071321604575387433392368234550933187781030673610053590180218832862388051178409496768910432470349486134796109577473681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanP6_exact : (q11EdgeS005G001082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G001082F03AtanP6 = N3.frac (905918071321604575387433392368234550933187781030673610053590180218832862388051178409496768910432470349486134796109577473681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3194b6c0a447bbb
  have hBridge2 : q11EdgeS005G001082F03AtanP5 = N3.frac (2912331242730287817518387861403143292048328367271612232202467776747689837325056610888060855483713885401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b0503d3186b10a83
  have hBridge3 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17636974091 : Int) * (-17636974091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311062855086605276281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F03AtanDown ^ 2) = (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanDown) := pow_two q11EdgeS005G001082F03AtanDown
  have hBridge10 : (q11EdgeS005G001082F03AtanDown ^ 2) = N3.frac (311062855086605276281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2912331242730287817518387861403143292048328367271612232202467776747689837325056610888060855483713885401 : Int) * (311062855086605276281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (905918071321604575387433392368234550933187781030673610053590180218832862388051178409496768910432470349486134796109577473681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F03AtanP5 * (q11EdgeS005G001082F03AtanDown ^ 2)) = N3.frac (905918071321604575387433392368234550933187781030673610053590180218832862388051178409496768910432470349486134796109577473681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (905918071321604575387433392368234550933187781030673610053590180218832862388051178409496768910432470349486134796109577473681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (905918071321604575387433392368234550933187781030673610053590180218832862388051178409496768910432470349486134796109577473681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F03AtanP5 * (q11EdgeS005G001082F03AtanDown ^ 2)) = q11EdgeS005G001082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F03AtanDown ^ 2) 5 q11EdgeS005G001082F03AtanP5 q11EdgeS005G001082F03AtanP6 q11EdgeS005G001082F03AtanP5_exact hBridge19
def q11EdgeS005G001082F03AtanSeries : QI := ⟨((-55025883610747702547268144769445153884592183247789595150181825996827945906497656634772718602776942856946176230030684110029741894457901982327091086009709209 : Rat) / (4095 * 2 ^ 507)), ((-55025883609187209334865310410845054678043402093278925639852671211381820094439176292441429370242835623866129608101478944659788504117561954611496116695977319 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G001082F03AtanShifted : QI := ⟨((34838076606141656010433013698500230993725987167585168136252122781358433512870809141467751216044383444138161601549261895618256825243740394318510673636434124802018835065527 : Rat) / (390529632568359375 * 2 ^ 507)), ((34838076606290476240519759456620747069978066957461054886814876933194255760582906724221297760499058704916138240831135313605543480578684528206371696938122744915931928827209 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G001082F03AtanPositive : QI := ⟨((222190654067321217318306685721217925436784992501123002263040662025796967985252294498796790259963114496063496280629414828553427749221254385668625772639901759517272524876471 : Rat) / (390529632568359375 * 2 ^ 507)), ((222190654067470037549211579339405256757037561292983082039014008778862425872181559937528954229727673930562602743402168222342281846664496767284925801407618253444258147964233 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G001082F03AtanValue : QI := ⟨((1493013791603 : Rat) / 1099511627776), ((1493013791605 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cf3d4e4ef5849f28 : q11EdgeS005G001082F03AtanSeries.lo = N3.frac (-55025883610747702547268144769445153884592183247789595150181825996827945906497656634772718602776942856946176230030684110029741894457901982327091086009709209) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b637d70dc7f194f7 : q11EdgeS005G001082F03AtanSeries.hi = N3.frac (-55025883609187209334865310410845054678043402093278925639852671211381820094439176292441429370242835623866129608101478944659788504117561954611496116695977319) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanSeries_exact : atser q11EdgeS005G001082F03AtanRatio = q11EdgeS005G001082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082F03AtanRatio q11EdgeS005G001082F03AtanDown q11EdgeS005G001082F03AtanUp q11EdgeS005G001082F03AtanH0 q11EdgeS005G001082F03AtanP6 q11EdgeS005G001082F03AtanSeries
    q11EdgeS005G001082F03AtanDown_exact q11EdgeS005G001082F03AtanUp_exact q11EdgeS005G001082F03AtanH0_exact q11EdgeS005G001082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F03AtanDown = N3.frac (-17636974091) (549755813888) := by simp only [q11EdgeS005G001082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082F03AtanUp = N3.frac (-35273948181) (1099511627776) := by simp only [q11EdgeS005G001082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082F03AtanH0 = N3.frac (794072094515551754373461823234628818419913382589646122029799639400788393523805027098287385342823277428567888980397492247) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_815960298f192708
  have hBridge7 : q11EdgeS005G001082F03AtanP6 = N3.frac (905918071321604575387433392368234550933187781030673610053590180218832862388051178409496768910432470349486134796109577473681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3194b6c0a447bbb
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-17636974091 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-17636974091 : Int) * (794072094515551754373461823234628818419913382589646122029799639400788393523805027098287385342823277428567888980397492247 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (-14005028957356889488454342114366770284473955887197759139098200570032847661552861454668047525763507296799356961181834977641712372477 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanH0) = N3.frac (-14005028957356889488454342114366770284473955887197759139098200570032847661552861454668047525763507296799356961181834977641712372477) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G001082F03AtanDown) = N3.frac (17636974091) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17636974091) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17636974091 : Int) * (905918071321604575387433392368234550933187781030673610053590180218832862388051178409496768910432470349486134796109577473681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (15977653552467830024655219028186789906219652766075771736792607130051575904197427021590313101621511779159012674562718185500269031398971 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G001082F03AtanDown) * q11EdgeS005G001082F03AtanP6) = N3.frac (15977653552467830024655219028186789906219652766075771736792607130051575904197427021590313101621511779159012674562718185500269031398971) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (15977653552467830024655219028186789906219652766075771736792607130051575904197427021590313101621511779159012674562718185500269031398971 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (15977653552467830024655219028186789906219652766075771736792607130051575904197427021590313101621511779159012674562718185500269031398971 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G001082F03AtanDown) * q11EdgeS005G001082F03AtanP6) / (13 : Rat)) = N3.frac (15977653552467830024655219028186789906219652766075771736792607130051575904197427021590313101621511779159012674562718185500269031398971) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-14005028957356889488454342114366770284473955887197759139098200570032847661552861454668047525763507296799356961181834977641712372477 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (15977653552467830024655219028186789906219652766075771736792607130051575904197427021590313101621511779159012674562718185500269031398971 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-55025883610747702547268144769445153884592183247789595150181825996827945906497656634772718602776942856946176230030684110029741894457901982327091086009709209 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanH0) - (((-q11EdgeS005G001082F03AtanDown) * q11EdgeS005G001082F03AtanP6) / (13 : Rat))) = N3.frac (-55025883610747702547268144769445153884592183247789595150181825996827945906497656634772718602776942856946176230030684110029741894457901982327091086009709209) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-14005028957356889488454342114366770284473955887197759139098200570032847661552861454668047525763507296799356961181834977641712372477 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (15977653552467830024655219028186789906219652766075771736792607130051575904197427021590313101621511779159012674562718185500269031398971 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-55025883610747702537202223031390420969059395260031917509263444754200209712318314142840225783132563833344278976009131689159563909483389525461921596228357479 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanH0) + (((-q11EdgeS005G001082F03AtanDown) * q11EdgeS005G001082F03AtanP6) / (13 : Rat))) = N3.frac (-55025883610747702537202223031390420969059395260031917509263444754200209712318314142840225783132563833344278976009131689159563909483389525461921596228357479) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-35273948181 : Int) * 549755813888 - (-17636974091 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G001082F03AtanUp - q11EdgeS005G001082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-55025883610747702537202223031390420969059395260031917509263444754200209712318314142840225783132563833344278976009131689159563909483389525461921596228357479 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-55025883609187209334865310410845054678043402093278925639852671211381820094439176292441429370242835623866129608101478944659788504117561954611496116695977319 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanH0) + (((-q11EdgeS005G001082F03AtanDown) * q11EdgeS005G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G001082F03AtanUp - q11EdgeS005G001082F03AtanDown)) = N3.frac (-55025883609187209334865310410845054678043402093278925639852671211381820094439176292441429370242835623866129608101478944659788504117561954611496116695977319) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G001082F03AtanSeries.lo = N3.frac (-55025883610747702547268144769445153884592183247789595150181825996827945906497656634772718602776942856946176230030684110029741894457901982327091086009709209) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf3d4e4ef5849f28
  have hBridge53 : q11EdgeS005G001082F03AtanSeries.hi = N3.frac (-55025883609187209334865310410845054678043402093278925639852671211381820094439176292441429370242835623866129608101478944659788504117561954611496116695977319) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b637d70dc7f194f7
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-55025883610747702547268144769445153884592183247789595150181825996827945906497656634772718602776942856946176230030684110029741894457901982327091086009709209 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-55025883610747702547268144769445153884592183247789595150181825996827945906497656634772718602776942856946176230030684110029741894457901982327091086009709209 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanH0) - (((-q11EdgeS005G001082F03AtanDown) * q11EdgeS005G001082F03AtanP6) / (13 : Rat))) = q11EdgeS005G001082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-55025883609187209334865310410845054678043402093278925639852671211381820094439176292441429370242835623866129608101478944659788504117561954611496116695977319 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-55025883609187209334865310410845054678043402093278925639852671211381820094439176292441429370242835623866129608101478944659788504117561954611496116695977319 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G001082F03AtanDown * q11EdgeS005G001082F03AtanH0) + (((-q11EdgeS005G001082F03AtanDown) * q11EdgeS005G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G001082F03AtanUp - q11EdgeS005G001082F03AtanDown)) = q11EdgeS005G001082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7a410dc30686ea80 : q11EdgeS005G001082F03AtanShifted.lo = N3.frac (34838076606141656010433013698500230993725987167585168136252122781358433512870809141467751216044383444138161601549261895618256825243740394318510673636434124802018835065527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0dc23917f259a7f : q11EdgeS005G001082F03AtanShifted.hi = N3.frac (34838076606290476240519759456620747069978066957461054886814876933194255760582906724221297760499058704916138240831135313605543480578684528206371696938122744915931928827209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanShifted_exact : atanS q11EdgeS005G001082F03AtanReduced = q11EdgeS005G001082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082F03AtanReduced q11EdgeS005G001082F03AtanRatio q11EdgeS005G001082F03AtanIndex q11EdgeS005G001082F03AtanSeries q11EdgeS005G001082F03AtanShifted
    q11EdgeS005G001082F03AtanIndex_exact q11EdgeS005G001082F03AtanRatio_exact q11EdgeS005G001082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082F03AtanSeries.lo = N3.frac (-55025883610747702547268144769445153884592183247789595150181825996827945906497656634772718602776942856946176230030684110029741894457901982327091086009709209) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf3d4e4ef5849f28
  have hBridge9 : q11EdgeS005G001082F03AtanSeries.hi = N3.frac (-55025883609187209334865310410845054678043402093278925639852671211381820094439176292441429370242835623866129608101478944659788504117561954611496116695977319) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b637d70dc7f194f7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-55025883610747702547268144769445153884592183247789595150181825996827945906497656634772718602776942856946176230030684110029741894457901982327091086009709209 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (34838076606141656010433013698500230993725987167585168136252122781358433512870809141467751216044383444138161601549261895618256825243740394318510673636434124802018835065527 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G001082F03AtanSeries.lo) = N3.frac (34838076606141656010433013698500230993725987167585168136252122781358433512870809141467751216044383444138161601549261895618256825243740394318510673636434124802018835065527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-55025883609187209334865310410845054678043402093278925639852671211381820094439176292441429370242835623866129608101478944659788504117561954611496116695977319 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (34838076606290476240519759456620747069978066957461054886814876933194255760582906724221297760499058704916138240831135313605543480578684528206371696938122744915931928827209 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G001082F03AtanSeries.hi) = N3.frac (34838076606290476240519759456620747069978066957461054886814876933194255760582906724221297760499058704916138240831135313605543480578684528206371696938122744915931928827209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082F03AtanShifted.lo = N3.frac (34838076606141656010433013698500230993725987167585168136252122781358433512870809141467751216044383444138161601549261895618256825243740394318510673636434124802018835065527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a410dc30686ea80
  have hBridge21 : q11EdgeS005G001082F03AtanShifted.hi = N3.frac (34838076606290476240519759456620747069978066957461054886814876933194255760582906724221297760499058704916138240831135313605543480578684528206371696938122744915931928827209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0dc23917f259a7f
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (34838076606141656010433013698500230993725987167585168136252122781358433512870809141467751216044383444138161601549261895618256825243740394318510673636434124802018835065527 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (34838076606141656010433013698500230993725987167585168136252122781358433512870809141467751216044383444138161601549261895618256825243740394318510673636434124802018835065527 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G001082F03AtanSeries.lo) = q11EdgeS005G001082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (34838076606290476240519759456620747069978066957461054886814876933194255760582906724221297760499058704916138240831135313605543480578684528206371696938122744915931928827209 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (34838076606290476240519759456620747069978066957461054886814876933194255760582906724221297760499058704916138240831135313605543480578684528206371696938122744915931928827209 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G001082F03AtanSeries.hi) = q11EdgeS005G001082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_58ff43ad2fe8f949 : q11EdgeS005G001082F03AtanPositive.lo = N3.frac (222190654067321217318306685721217925436784992501123002263040662025796967985252294498796790259963114496063496280629414828553427749221254385668625772639901759517272524876471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_450e1bb254a14624 : q11EdgeS005G001082F03AtanPositive.hi = N3.frac (222190654067470037549211579339405256757037561292983082039014008778862425872181559937528954229727673930562602743402168222342281846664496767284925801407618253444258147964233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F03AtanPositive_exact : atanP q11EdgeS005G001082F03AtanMagnitude = q11EdgeS005G001082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082F03AtanMagnitude q11EdgeS005G001082F03AtanReduced q11EdgeS005G001082F03AtanShifted q11EdgeS005G001082F03AtanPositive
    q11EdgeS005G001082F03AtanReduced_exact q11EdgeS005G001082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F03AtanMagnitude = N3.frac (38282326793540609292741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8276051446850000000000 < (38282326793540609292741 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G001082F03AtanShifted.lo = N3.frac (34838076606141656010433013698500230993725987167585168136252122781358433512870809141467751216044383444138161601549261895618256825243740394318510673636434124802018835065527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a410dc30686ea80
  have hBridge24 : q11EdgeS005G001082F03AtanShifted.hi = N3.frac (34838076606290476240519759456620747069978066957461054886814876933194255760582906724221297760499058704916138240831135313605543480578684528206371696938122744915931928827209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0dc23917f259a7f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (34838076606290476240519759456620747069978066957461054886814876933194255760582906724221297760499058704916138240831135313605543480578684528206371696938122744915931928827209 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (222190654067321217318306685721217925436784992501123002263040662025796967985252294498796790259963114496063496280629414828553427749221254385668625772639901759517272524876471 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082F03AtanShifted.hi) = N3.frac (222190654067321217318306685721217925436784992501123002263040662025796967985252294498796790259963114496063496280629414828553427749221254385668625772639901759517272524876471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (34838076606141656010433013698500230993725987167585168136252122781358433512870809141467751216044383444138161601549261895618256825243740394318510673636434124802018835065527 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (222190654067470037549211579339405256757037561292983082039014008778862425872181559937528954229727673930562602743402168222342281846664496767284925801407618253444258147964233 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082F03AtanShifted.lo) = N3.frac (222190654067470037549211579339405256757037561292983082039014008778862425872181559937528954229727673930562602743402168222342281846664496767284925801407618253444258147964233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G001082F03AtanPositive.lo = N3.frac (222190654067321217318306685721217925436784992501123002263040662025796967985252294498796790259963114496063496280629414828553427749221254385668625772639901759517272524876471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58ff43ad2fe8f949
  have hBridge46 : q11EdgeS005G001082F03AtanPositive.hi = N3.frac (222190654067470037549211579339405256757037561292983082039014008778862425872181559937528954229727673930562602743402168222342281846664496767284925801407618253444258147964233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_450e1bb254a14624
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (222190654067321217318306685721217925436784992501123002263040662025796967985252294498796790259963114496063496280629414828553427749221254385668625772639901759517272524876471 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (222190654067321217318306685721217925436784992501123002263040662025796967985252294498796790259963114496063496280629414828553427749221254385668625772639901759517272524876471 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082F03AtanShifted.hi) = q11EdgeS005G001082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (222190654067470037549211579339405256757037561292983082039014008778862425872181559937528954229727673930562602743402168222342281846664496767284925801407618253444258147964233 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (222190654067470037549211579339405256757037561292983082039014008778862425872181559937528954229727673930562602743402168222342281846664496767284925801407618253444258147964233 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082F03AtanShifted.lo) = q11EdgeS005G001082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G001082F03AtanValue_exact : atanI q11EdgeS005G001082F03AtanArgument = q11EdgeS005G001082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082F03AtanArgument q11EdgeS005G001082F03AtanMagnitude q11EdgeS005G001082F03AtanPositive q11EdgeS005G001082F03AtanValue
    q11EdgeS005G001082F03AtanMagnitude_exact q11EdgeS005G001082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F03AtanArgument = N3.frac (38282326793540609292741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (38282326793540609292741 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082F03AtanPositive.lo = N3.frac (222190654067321217318306685721217925436784992501123002263040662025796967985252294498796790259963114496063496280629414828553427749221254385668625772639901759517272524876471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58ff43ad2fe8f949
  have hBridge10 : q11EdgeS005G001082F03AtanPositive.hi = N3.frac (222190654067470037549211579339405256757037561292983082039014008778862425872181559937528954229727673930562602743402168222342281846664496767284925801407618253444258147964233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_450e1bb254a14624
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1493013791603 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (222190654067321217318306685721217925436784992501123002263040662025796967985252294498796790259963114496063496280629414828553427749221254385668625772639901759517272524876471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127166669103288973615693910129945804838324566671501350074727122014943998381634666751936188788017561242856197769591019260125748095119554133861837714314813814730082532458496 rfl
  have hInt13 : (222190654067321217318306685721217925436784992501123002263040662025796967985252294498796790259963114496063496280629414828553427749221254385668625772639901759517272524876471 : Int) * 1099511627776 < ((1493013791603 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36462902910074075184403890266892800243793953574425777768706449180779486680342167992289775910158433917457290652068630285562052998086020628752668150901186185269917467541503 rfl
  have hBridge14 : (rdn q11EdgeS005G001082F03AtanPositive.lo) = N3.frac (1493013791603) 1099511627776 := root129_rdn_cert (1493013791603 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1493013791605 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (222190654067470037549211579339405256757037561292983082039014008778862425872181559937528954229727673930562602743402168222342281846664496767284925801407618253444258147964233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 127166671418165688392863008165436267539700099739246125484779469955594510032038236090479015391452164183334339734142666440024697784163001856034921485242394748904886457335807 rfl
  have hInt17 : (222190654067470037549211579339405256757037561292983082039014008778862425872181559937528954229727673930562602743402168222342281846664496767284925801407618253444258147964233 : Int) * 1099511627776 ≤ (1493013791605 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36462900595197360407234792231402337542418420506681002358654101240128975029938598653746949306723830976979148687516983105663103309042572906579584379973605251095113542664192 rfl
  have hBridge18 : (rup q11EdgeS005G001082F03AtanPositive.hi) = N3.frac (1493013791605) 1099511627776 := root129_rup_cert (1493013791605 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082F03AtanValue.lo = N3.frac (1493013791603) (1099511627776) := by simp only [q11EdgeS005G001082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082F03AtanValue.hi = N3.frac (1493013791605) (1099511627776) := by simp only [q11EdgeS005G001082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1493013791603 : Int) * 1099511627776 = (1493013791603 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082F03AtanPositive.lo) = q11EdgeS005G001082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1493013791605 : Int) * 1099511627776 = (1493013791605 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082F03AtanPositive.hi) = q11EdgeS005G001082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082F03 : EV := ⟨⟨((5151476044989 : Rat) / 1099511627776), ((643934505625 : Rat) / 137438953472)⟩, ⟨((3602165504911 : Rat) / 2199023255552), ((1801082752457 : Rat) / 1099511627776)⟩, ⟨((1493013791603 : Rat) / 1099511627776), ((1493013791605 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082F03AtU_exact : edge q11EdgeS005G001082F03U q11EdgeS005G001082Y = q11EdgeS005G001082F03 := by
  refine q11Edge082_exact q11EdgeS005G001082F03U q11EdgeS005G001082Y q11EdgeS005G001082F03LogArgument q11EdgeS005G001082F03AtanArgument q11EdgeS005G001082F03LogValue q11EdgeS005G001082F03AtanValue q11EdgeS005G001082F03
    q11EdgeS005G001082F03LogArgument_exact q11EdgeS005G001082F03AtanArgument_exact q11EdgeS005G001082F03LogValue_exact q11EdgeS005G001082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F03U = N3.frac (38282326793540609292741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (38282326793540609292741 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082F03LogValue.lo = N3.frac (3602165504911) (1099511627776) := by simp only [q11EdgeS005G001082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082F03LogValue.hi = N3.frac (1801082752457) (549755813888) := by simp only [q11EdgeS005G001082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3602165504911 : Int) * (2199023255552 : Int) = (3602165504911 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.lo) = N3.frac (3602165504911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1801082752457 : Int) * (1099511627776 : Int) = (1801082752457 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.hi) = N3.frac (1801082752457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082F03AtanValue.lo = N3.frac (1493013791603) (1099511627776) := by simp only [q11EdgeS005G001082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082F03AtanValue.hi = N3.frac (1493013791605) (1099511627776) := by simp only [q11EdgeS005G001082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3602165504911 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1403142249359 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.lo) - (1 : Rat)) = N3.frac (1403142249359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (38282326793540609292741 : Int) * (1403142249359 : Int) * (16739391193479017258236604579840000 : Int) = (53715550127784884514727984850603019 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.lo) - (1 : Rat))) = N3.frac (53715550127784884514727984850603019) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (1493013791603 : Int) * (13077649369905482232997347328 : Int) = (19306654609629707079375859375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082F03AtanValue.lo) = N3.frac (19306654609629707079375859375) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((53715550127784884514727984850603019 : Int) * 13077649369905482232997347328 + (19306654609629707079375859375 : Int) * 16739391193479017258236604579840000) * (16739391193479017258236604579840000 : Int) = (78428068028110909576329084850603019 : Int) * 16739391193479017258236604579840000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F03AtanValue.lo)) = N3.frac (78428068028110909576329084850603019) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1801082752457 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (701571124681 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.hi) - (1 : Rat)) = N3.frac (701571124681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (38282326793540609292741 : Int) * (701571124681 : Int) * (8369695596739508629118302289920000 : Int) = (26857775063949865747554303339240621 : Int) * 7612193800686790045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.hi) - (1 : Rat))) = N3.frac (26857775063949865747554303339240621) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (1493013791605 : Int) * (13077649369905482232997347328 : Int) = (19306654609655569740147265625 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082F03AtanValue.hi) = N3.frac (19306654609655569740147265625) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((26857775063949865747554303339240621 : Int) * 13077649369905482232997347328 + (19306654609655569740147265625 : Int) * 8369695596739508629118302289920000) * (8369695596739508629118302289920000 : Int) = (39214034014129430381248553339240621 : Int) * 8369695596739508629118302289920000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F03AtanValue.hi)) = N3.frac (39214034014129430381248553339240621) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (16739391193479017258236604579840000 : Nat) := by decide +kernel
  have hInt79 : (5151476044989 : Int) * 16739391193479017258236604579840000 ≤ (78428068028110909576329084850603019 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (78428068028110909576329084850603019 : Int) * 1099511627776 < ((5151476044989 : Int)+1) * 16739391193479017258236604579840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F03AtanValue.lo))) = N3.frac (5151476044989) 1099511627776 := root129_rdn_cert (5151476044989 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8369695596739508629118302289920000 : Nat) := by decide +kernel
  have hInt83 : ((5151476045000 : Int)-1) * 8369695596739508629118302289920000 < (39214034014129430381248553339240621 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (39214034014129430381248553339240621 : Int) * 1099511627776 ≤ (5151476045000 : Int) * 8369695596739508629118302289920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F03AtanValue.hi))) = N3.frac (5151476045000) 1099511627776 := root129_rup_cert (5151476045000 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082F03.g.lo = N3.frac (5151476044989) (1099511627776) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5151476044989 : Int) * 1099511627776 = (5151476044989 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F03AtanValue.lo))) = q11EdgeS005G001082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082F03.g.hi = N3.frac (643934505625) (137438953472) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5151476045000 : Int) * 137438953472 = (643934505625 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F03AtanValue.hi))) = q11EdgeS005G001082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082F03.l.lo = N3.frac (3602165504911) (2199023255552) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3602165504911 : Int) * 2199023255552 = (3602165504911 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.lo) = q11EdgeS005G001082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082F03.l.hi = N3.frac (1801082752457) (1099511627776) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1801082752457 : Int) * 1099511627776 = (1801082752457 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F03LogValue.hi) = q11EdgeS005G001082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082F03.a.lo = N3.frac (1493013791603) (1099511627776) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1493013791603 : Int) * 1099511627776 = (1493013791603 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082F03AtanValue.lo = q11EdgeS005G001082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082F03.a.hi = N3.frac (1493013791605) (1099511627776) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1493013791605 : Int) * 1099511627776 = (1493013791605 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082F03AtanValue.hi = q11EdgeS005G001082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082F03_exact : edge (q11EdgeS005G001082X + frequencyEdge 3) q11EdgeS005G001082Y = q11EdgeS005G001082F03 := by
  rw [q11EdgeS005G001082F03U_exact]
  exact q11EdgeS005G001082F03AtU_exact

end Li2Lean.P0.Q11Data
end
