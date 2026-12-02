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

def q11EdgeS005G001082F02U : Rat := ((30670132992853819247741 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082F02LogArgument : Rat := ((1009150085350248350198343238449957007133603081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082F02AtanArgument : Rat := ((30670132992853819247741 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082F02U_exact : q11EdgeS005G001082X + frequencyEdge 2 = q11EdgeS005G001082F02U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 2 + (5 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (30670132992853819247741 : Int) * 7612193800686790045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X + frequencyEdge 2) = N3.frac (30670132992853819247741) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082F02U = N3.frac (30670132992853819247741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30670132992853819247741 : Int) * 7612193800686790045000 = (30670132992853819247741 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X + frequencyEdge 2) = q11EdgeS005G001082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082F02LogArgument_exact : q11EdgeS005G001082F02U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082F02LogArgument := by
  have hBridge1 : q11EdgeS005G001082F02U = N3.frac (30670132992853819247741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30670132992853819247741 : Int) * (30670132992853819247741 : Int) * (57945494459214397845373122565911102025000000 : Int) = (940657057799340371823420738449957007133603081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F02U * q11EdgeS005G001082F02U) = N3.frac (940657057799340371823420738449957007133603081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02U ^ 2) = (q11EdgeS005G001082F02U * q11EdgeS005G001082F02U) := pow_two q11EdgeS005G001082F02U
  have hBridge8 : (q11EdgeS005G001082F02U ^ 2) = N3.frac (940657057799340371823420738449957007133603081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((940657057799340371823420738449957007133603081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (1009150085350248350198343238449957007133603081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082F02U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (1009150085350248350198343238449957007133603081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082F02LogArgument = N3.frac (1009150085350248350198343238449957007133603081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1009150085350248350198343238449957007133603081 : Int) * 57945494459214397845373122565911102025000000 = (1009150085350248350198343238449957007133603081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082F02U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082F02AtanArgument_exact : q11EdgeS005G001082F02U / q11EdgeS005G001082Y = q11EdgeS005G001082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G001082F02U = N3.frac (30670132992853819247741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (30670132992853819247741 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (30670132992853819247741 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F02U / q11EdgeS005G001082Y) = N3.frac (30670132992853819247741) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082F02AtanArgument = N3.frac (30670132992853819247741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30670132992853819247741 : Int) * 8276051446850000000000 = (30670132992853819247741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082F02U / q11EdgeS005G001082Y) = q11EdgeS005G001082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082F02LogK : Int := 4
def q11EdgeS005G001082F02LogDown : Rat := ((74799027151 : Rat) / 68719476736)
def q11EdgeS005G001082F02LogUp : Rat := ((1196784434417 : Rat) / 1099511627776)
def q11EdgeS005G001082F02LogY : Rat := ((6079550415 : Rat) / 143518503887)
theorem q11EdgeS005G001082F02LogK_exact : logRed q11EdgeS005G001082F02LogArgument = q11EdgeS005G001082F02LogK := by
  have hBridge1 : q11EdgeS005G001082F02LogArgument = N3.frac (1009150085350248350198343238449957007133603081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (23908682108117337601702898218016253245931321 : Int) * 1009150085350248350198343238449957007133603081 + (-416381788009436158055428649528930392323761048 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082F02LogArgument.num = (1009150085350248350198343238449957007133603081 : Int) ∧ q11EdgeS005G001082F02LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (23908682108117337601702898218016253245931321) (-416381788009436158055428649528930392323761048) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1009150085350248350198343238449957007133603081 := by decide +kernel
  have hInt6 : (1009150085350248350198343238449957007133603081 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1009150085350248350198343238449957007133603081 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 57945494459214397845373122565911102025000000 := by decide +kernel
  have hInt9 : (57945494459214397845373122565911102025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 57945494459214397845373122565911102025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (927127911347430365525969961054577632400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1009150085350248350198343238449957007133603081 : Int) * 1 * (927127911347430365525969961054577632400000000 : Int) = (1009150085350248350198343238449957007133603081 : Int) * 57945494459214397845373122565911102025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F02LogArgument / pow2z (4 : Int)) = N3.frac (1009150085350248350198343238449957007133603081) (927127911347430365525969961054577632400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (927127911347430365525969961054577632400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1009150085350248350198343238449957007133603081 : Int) * 3 ≤ (4 : Int) * 927127911347430365525969961054577632400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (927127911347430365525969961054577632400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 927127911347430365525969961054577632400000000 ≤ (1009150085350248350198343238449957007133603081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 145 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1009150085350248350198343238449957007133603081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G001082F02LogDown_exact : rdn (q11EdgeS005G001082F02LogArgument / pow2z q11EdgeS005G001082F02LogK) = q11EdgeS005G001082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G001082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F02LogArgument = N3.frac (1009150085350248350198343238449957007133603081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (927127911347430365525969961054577632400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1009150085350248350198343238449957007133603081 : Int) * 1 * (927127911347430365525969961054577632400000000 : Int) = (1009150085350248350198343238449957007133603081 : Int) * 57945494459214397845373122565911102025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F02LogArgument / pow2z q11EdgeS005G001082F02LogK) = N3.frac (1009150085350248350198343238449957007133603081) (927127911347430365525969961054577632400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (927127911347430365525969961054577632400000000 : Nat) := by decide +kernel
  have hInt17 : (1196784434416 : Int) * 927127911347430365525969961054577632400000000 ≤ (1009150085350248350198343238449957007133603081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1009150085350248350198343238449957007133603081 : Int) * 1099511627776 < ((1196784434416 : Int)+1) * 927127911347430365525969961054577632400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082F02LogArgument / pow2z q11EdgeS005G001082F02LogK)) = N3.frac (1196784434416) 1099511627776 := root129_rdn_cert (1196784434416 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082F02LogDown = N3.frac (74799027151) (68719476736) := by simp only [q11EdgeS005G001082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1196784434416 : Int) * 68719476736 = (74799027151 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082F02LogArgument / pow2z q11EdgeS005G001082F02LogK)) = q11EdgeS005G001082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082F02LogUp_exact : rup (q11EdgeS005G001082F02LogArgument / pow2z q11EdgeS005G001082F02LogK) = q11EdgeS005G001082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G001082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F02LogArgument = N3.frac (1009150085350248350198343238449957007133603081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (927127911347430365525969961054577632400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1009150085350248350198343238449957007133603081 : Int) * 1 * (927127911347430365525969961054577632400000000 : Int) = (1009150085350248350198343238449957007133603081 : Int) * 57945494459214397845373122565911102025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F02LogArgument / pow2z q11EdgeS005G001082F02LogK) = N3.frac (1009150085350248350198343238449957007133603081) (927127911347430365525969961054577632400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (927127911347430365525969961054577632400000000 : Nat) := by decide +kernel
  have hInt17 : ((1196784434417 : Int)-1) * 927127911347430365525969961054577632400000000 < (1009150085350248350198343238449957007133603081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1009150085350248350198343238449957007133603081 : Int) * 1099511627776 ≤ (1196784434417 : Int) * 927127911347430365525969961054577632400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082F02LogArgument / pow2z q11EdgeS005G001082F02LogK)) = N3.frac (1196784434417) 1099511627776 := root129_rup_cert (1196784434417 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082F02LogUp = N3.frac (1196784434417) (1099511627776) := by simp only [q11EdgeS005G001082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1196784434417 : Int) * 1099511627776 = (1196784434417 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082F02LogArgument / pow2z q11EdgeS005G001082F02LogK)) = q11EdgeS005G001082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082F02LogY_exact : logCoordinate q11EdgeS005G001082F02LogDown = q11EdgeS005G001082F02LogY := by
  have hBridge1 : q11EdgeS005G001082F02LogDown = N3.frac (74799027151) (68719476736) := by simp only [q11EdgeS005G001082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((74799027151 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (6079550415 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082F02LogDown - (1 : Rat)) = N3.frac (6079550415) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((74799027151 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (143518503887 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082F02LogDown + (1 : Rat)) = N3.frac (143518503887) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6079550415 : Int) * 68719476736 * (143518503887 : Int) = (6079550415 : Int) * 68719476736 * (143518503887 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082F02LogDown - (1 : Rat)) / (q11EdgeS005G001082F02LogDown + (1 : Rat))) = N3.frac (6079550415) (143518503887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082F02LogDown = ((q11EdgeS005G001082F02LogDown - (1 : Rat)) / (q11EdgeS005G001082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082F02LogDown = N3.frac (6079550415) (143518503887) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6079550415 : Int) * 143518503887 = (6079550415 : Int) * 143518503887 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082F02LogDown = q11EdgeS005G001082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082F02LogH0 : Rat := ((285647009816712017612922628981226060822490248704777497465721518407548494872419965948027192678932621405308446181148 : Rat) / 285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373)
def q11EdgeS005G001082F02LogH1 : Rat := ((13874643968896323923798010168424760076807620555287873878915668408993728689278139078790885997 : Rat) / 41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151)
def q11EdgeS005G001082F02LogH2 : Rat := ((673744429938816504273950085027993460580459898244092993318269083676768 : Rat) / 3364403839717091562356446883066021661996414368029520144259068402434465)
def q11EdgeS005G001082F02LogH3 : Rat := ((4673377642230496915699602553076164391312087671 : Rat) / 32667982841108601474459012655835374578247542797)
def q11EdgeS005G001082F02LogH4 : Rat := ((226905818936827915246484 : Rat) / 2039158534838320576768131)
def q11EdgeS005G001082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082F02LogP1 : Rat := ((36960933248526672225 : Rat) / 20597560957962834108769)
def q11EdgeS005G001082F02LogP2 : Rat := ((1366110586602044423407878657232586450625 : Rat) / 424259517416994824343623540984874994522695361)
def q11EdgeS005G001082F02LogP3 : Rat := ((50492722201503779576151005653282569746874571528455521390625 : Rat) / 8738711271992445616510251644327328992198478877998753621452125720609)
def q11EdgeS005G001082F02LogP4 : Rat := ((1866258134826181916481995946654328699579537204454149976038740078264335562890625 : Rat) / 179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321)
def q11EdgeS005G001082F02LogP5 : Rat := ((68978642345830400222089018396305548973075336882651276964888818573114422362289048299054232900390625 : Rat) / 3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849)
def q11EdgeS005G001082F02LogP6 : Rat := ((2549514995318232688779514300417301522872680651052282309929826174960654013354167484667927972923978681987316933837890625 : Rat) / 76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881)
theorem q11EdgeS005G001082F02LogH6_exact : hsum (q11EdgeS005G001082F02LogY ^ 2) 6 0 = q11EdgeS005G001082F02LogH6 := by
  have hBridge1 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge8 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082F02LogH5_exact : hsum (q11EdgeS005G001082F02LogY ^ 2) 5 1 = q11EdgeS005G001082F02LogH5 := by
  have hBridge1 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge8 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36960933248526672225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20597560957962834108769 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH6)) = q11EdgeS005G001082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 5 0 q11EdgeS005G001082F02LogH6 q11EdgeS005G001082F02LogH5 q11EdgeS005G001082F02LogH6_exact hBridge32
theorem q11EdgeS005G001082F02LogH4_exact : hsum (q11EdgeS005G001082F02LogY ^ 2) 4 2 = q11EdgeS005G001082F02LogH4 := by
  have hBridge1 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge8 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F02LogH4 = N3.frac (226905818936827915246484) (2039158534838320576768131) := by simp only [q11EdgeS005G001082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (226573170537591175196459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36960933248526672225 : Int) * (1 : Int) * (226573170537591175196459 : Int) = (36960933248526672225 : Int) * 20597560957962834108769 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH5) = N3.frac (36960933248526672225) (226573170537591175196459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (226573170537591175196459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2039158534838320576768131 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 226573170537591175196459 + (36960933248526672225 : Int) * 9) * (2039158534838320576768131 : Int) = (226905818936827915246484 : Int) * 9 * 226573170537591175196459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH5)) = N3.frac (226905818936827915246484) (2039158534838320576768131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2039158534838320576768131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2039158534838320576768131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (226905818936827915246484 : Int) * 2039158534838320576768131 = (226905818936827915246484 : Int) * 2039158534838320576768131 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH5)) = q11EdgeS005G001082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 4 1 q11EdgeS005G001082F02LogH5 q11EdgeS005G001082F02LogH4 q11EdgeS005G001082F02LogH5_exact hBridge32
theorem q11EdgeS005G001082F02LogH3_exact : hsum (q11EdgeS005G001082F02LogY ^ 2) 3 3 = q11EdgeS005G001082F02LogH3 := by
  have hBridge1 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge8 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F02LogH3 = N3.frac (4673377642230496915699602553076164391312087671) (32667982841108601474459012655835374578247542797) := by simp only [q11EdgeS005G001082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F02LogH4 = N3.frac (226905818936827915246484) (2039158534838320576768131) := by simp only [q11EdgeS005G001082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2039158534838320576768131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4666854691586943067779858950833624939749648971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36960933248526672225 : Int) * (226905818936827915246484 : Int) * (4666854691586943067779858950833624939749648971 : Int) = (931850091936263988534800320362778794634100 : Int) * 20597560957962834108769 * 2039158534838320576768131 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH4) = N3.frac (931850091936263988534800320362778794634100) (4666854691586943067779858950833624939749648971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4666854691586943067779858950833624939749648971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32667982841108601474459012655835374578247542797 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4666854691586943067779858950833624939749648971 + (931850091936263988534800320362778794634100 : Int) * 7) * (32667982841108601474459012655835374578247542797 : Int) = (4673377642230496915699602553076164391312087671 : Int) * 7 * 4666854691586943067779858950833624939749648971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH4)) = N3.frac (4673377642230496915699602553076164391312087671) (32667982841108601474459012655835374578247542797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32667982841108601474459012655835374578247542797 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32667982841108601474459012655835374578247542797 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4673377642230496915699602553076164391312087671 : Int) * 32667982841108601474459012655835374578247542797 = (4673377642230496915699602553076164391312087671 : Int) * 32667982841108601474459012655835374578247542797 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH4)) = q11EdgeS005G001082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 3 2 q11EdgeS005G001082F02LogH4 q11EdgeS005G001082F02LogH3 q11EdgeS005G001082F02LogH4_exact hBridge32
theorem q11EdgeS005G001082F02LogH2_exact : hsum (q11EdgeS005G001082F02LogY ^ 2) 2 4 = q11EdgeS005G001082F02LogH2 := by
  have hBridge1 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge8 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F02LogH2 = N3.frac (673744429938816504273950085027993460580459898244092993318269083676768) (3364403839717091562356446883066021661996414368029520144259068402434465) := by simp only [q11EdgeS005G001082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F02LogH3 = N3.frac (4673377642230496915699602553076164391312087671) (32667982841108601474459012655835374578247542797) := by simp only [q11EdgeS005G001082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32667982841108601474459012655835374578247542797 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (672880767943418312471289376613204332399282873605904028851813680486893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36960933248526672225 : Int) * (4673377642230496915699602553076164391312087671 : Int) * (672880767943418312471289376613204332399282873605904028851813680486893 : Int) = (172732399079638360532141682957825636235404927637792893291080637975 : Int) * 20597560957962834108769 * 32667982841108601474459012655835374578247542797 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH3) = N3.frac (172732399079638360532141682957825636235404927637792893291080637975) (672880767943418312471289376613204332399282873605904028851813680486893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (672880767943418312471289376613204332399282873605904028851813680486893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3364403839717091562356446883066021661996414368029520144259068402434465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 672880767943418312471289376613204332399282873605904028851813680486893 + (172732399079638360532141682957825636235404927637792893291080637975 : Int) * 5) * (3364403839717091562356446883066021661996414368029520144259068402434465 : Int) = (673744429938816504273950085027993460580459898244092993318269083676768 : Int) * 5 * 672880767943418312471289376613204332399282873605904028851813680486893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH3)) = N3.frac (673744429938816504273950085027993460580459898244092993318269083676768) (3364403839717091562356446883066021661996414368029520144259068402434465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3364403839717091562356446883066021661996414368029520144259068402434465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3364403839717091562356446883066021661996414368029520144259068402434465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (673744429938816504273950085027993460580459898244092993318269083676768 : Int) * 3364403839717091562356446883066021661996414368029520144259068402434465 = (673744429938816504273950085027993460580459898244092993318269083676768 : Int) * 3364403839717091562356446883066021661996414368029520144259068402434465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH3)) = q11EdgeS005G001082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 2 3 q11EdgeS005G001082F02LogH3 q11EdgeS005G001082F02LogH2 q11EdgeS005G001082F02LogH3_exact hBridge32
theorem q11EdgeS005G001082F02LogH1_exact : hsum (q11EdgeS005G001082F02LogY ^ 2) 1 5 = q11EdgeS005G001082F02LogH1 := by
  have hBridge1 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge8 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F02LogH1 = N3.frac (13874643968896323923798010168424760076807620555287873878915668408993728689278139078790885997) (41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151) := by simp only [q11EdgeS005G001082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F02LogH2 = N3.frac (673744429938816504273950085027993460580459898244092993318269083676768) (3364403839717091562356446883066021661996414368029520144259068402434465) := by simp only [q11EdgeS005G001082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3364403839717091562356446883066021661996414368029520144259068402434465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13859702635155402772588057723084654312522391237206687786430184882791382494457440347640864717 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36960933248526672225 : Int) * (673744429938816504273950085027993460580459898244092993318269083676768 : Int) * (13859702635155402772588057723084654312522391237206687786430184882791382494457440347640864717 : Int) = (4980444580307050403317481780035254761743106027062030828494508734115398273566243716673760 : Int) * 20597560957962834108769 * 3364403839717091562356446883066021661996414368029520144259068402434465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH2) = N3.frac (4980444580307050403317481780035254761743106027062030828494508734115398273566243716673760) (13859702635155402772588057723084654312522391237206687786430184882791382494457440347640864717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13859702635155402772588057723084654312522391237206687786430184882791382494457440347640864717 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13859702635155402772588057723084654312522391237206687786430184882791382494457440347640864717 + (4980444580307050403317481780035254761743106027062030828494508734115398273566243716673760 : Int) * 3) * (41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151 : Int) = (13874643968896323923798010168424760076807620555287873878915668408993728689278139078790885997 : Int) * 3 * 13859702635155402772588057723084654312522391237206687786430184882791382494457440347640864717 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH2)) = N3.frac (13874643968896323923798010168424760076807620555287873878915668408993728689278139078790885997) (41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13874643968896323923798010168424760076807620555287873878915668408993728689278139078790885997 : Int) * 41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151 = (13874643968896323923798010168424760076807620555287873878915668408993728689278139078790885997 : Int) * 41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH2)) = q11EdgeS005G001082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 1 4 q11EdgeS005G001082F02LogH2 q11EdgeS005G001082F02LogH1 q11EdgeS005G001082F02LogH2_exact hBridge32
theorem q11EdgeS005G001082F02LogH0_exact : hsum (q11EdgeS005G001082F02LogY ^ 2) 0 6 = q11EdgeS005G001082F02LogH0 := by
  have hBridge1 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge8 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F02LogH0 = N3.frac (285647009816712017612922628981226060822490248704777497465721518407548494872419965948027192678932621405308446181148) (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373) := by simp only [q11EdgeS005G001082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F02LogH1 = N3.frac (13874643968896323923798010168424760076807620555287873878915668408993728689278139078790885997) (41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151) := by simp only [q11EdgeS005G001082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36960933248526672225 : Int) * (13874643968896323923798010168424760076807620555287873878915668408993728689278139078790885997 : Int) * (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 : Int) = (170939929860483402130088383395213407658426236472150413425751351579149154867786256298892867012793724831253777775 : Int) * 20597560957962834108769 * 41579107905466208317764173169253962937567173711620063359290554648374147483372321042922594151 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH1) = N3.frac (170939929860483402130088383395213407658426236472150413425751351579149154867786256298892867012793724831253777775) (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 + (170939929860483402130088383395213407658426236472150413425751351579149154867786256298892867012793724831253777775 : Int) * 1) * (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 : Int) = (285647009816712017612922628981226060822490248704777497465721518407548494872419965948027192678932621405308446181148 : Int) * 1 * 285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH1)) = N3.frac (285647009816712017612922628981226060822490248704777497465721518407548494872419965948027192678932621405308446181148) (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (285647009816712017612922628981226060822490248704777497465721518407548494872419965948027192678932621405308446181148 : Int) * 285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 = (285647009816712017612922628981226060822490248704777497465721518407548494872419965948027192678932621405308446181148 : Int) * 285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082F02LogY ^ 2) * q11EdgeS005G001082F02LogH1)) = q11EdgeS005G001082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 0 5 q11EdgeS005G001082F02LogH1 q11EdgeS005G001082F02LogH0 q11EdgeS005G001082F02LogH1_exact hBridge32
theorem q11EdgeS005G001082F02LogP0_exact : (q11EdgeS005G001082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082F02LogP0 := by
  have hBridge1 : q11EdgeS005G001082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082F02LogP1_exact : (q11EdgeS005G001082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082F02LogP1 := by
  have hBridge1 : q11EdgeS005G001082F02LogP1 = N3.frac (36960933248526672225) (20597560957962834108769) := by simp only [q11EdgeS005G001082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge10 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (36960933248526672225 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 1 * 20597560957962834108769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F02LogP0 * (q11EdgeS005G001082F02LogY ^ 2)) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36960933248526672225 : Int) * 20597560957962834108769 = (36960933248526672225 : Int) * 20597560957962834108769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F02LogP0 * (q11EdgeS005G001082F02LogY ^ 2)) = q11EdgeS005G001082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 0 q11EdgeS005G001082F02LogP0 q11EdgeS005G001082F02LogP1 q11EdgeS005G001082F02LogP0_exact hBridge19
theorem q11EdgeS005G001082F02LogP2_exact : (q11EdgeS005G001082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082F02LogP2 := by
  have hBridge1 : q11EdgeS005G001082F02LogP2 = N3.frac (1366110586602044423407878657232586450625) (424259517416994824343623540984874994522695361) := by simp only [q11EdgeS005G001082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F02LogP1 = N3.frac (36960933248526672225) (20597560957962834108769) := by simp only [q11EdgeS005G001082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge10 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge9.trans hBridge8
  have hInt11 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (424259517416994824343623540984874994522695361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36960933248526672225 : Int) * (36960933248526672225 : Int) * (424259517416994824343623540984874994522695361 : Int) = (1366110586602044423407878657232586450625 : Int) * 20597560957962834108769 * 20597560957962834108769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F02LogP1 * (q11EdgeS005G001082F02LogY ^ 2)) = N3.frac (1366110586602044423407878657232586450625) (424259517416994824343623540984874994522695361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (424259517416994824343623540984874994522695361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (424259517416994824343623540984874994522695361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1366110586602044423407878657232586450625 : Int) * 424259517416994824343623540984874994522695361 = (1366110586602044423407878657232586450625 : Int) * 424259517416994824343623540984874994522695361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F02LogP1 * (q11EdgeS005G001082F02LogY ^ 2)) = q11EdgeS005G001082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 1 q11EdgeS005G001082F02LogP1 q11EdgeS005G001082F02LogP2 q11EdgeS005G001082F02LogP1_exact hBridge19
theorem q11EdgeS005G001082F02LogP3_exact : (q11EdgeS005G001082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082F02LogP3 := by
  have hBridge1 : q11EdgeS005G001082F02LogP3 = N3.frac (50492722201503779576151005653282569746874571528455521390625) (8738711271992445616510251644327328992198478877998753621452125720609) := by simp only [q11EdgeS005G001082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F02LogP2 = N3.frac (1366110586602044423407878657232586450625) (424259517416994824343623540984874994522695361) := by simp only [q11EdgeS005G001082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge10 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge9.trans hBridge8
  have hInt11 : (424259517416994824343623540984874994522695361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8738711271992445616510251644327328992198478877998753621452125720609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1366110586602044423407878657232586450625 : Int) * (36960933248526672225 : Int) * (8738711271992445616510251644327328992198478877998753621452125720609 : Int) = (50492722201503779576151005653282569746874571528455521390625 : Int) * 424259517416994824343623540984874994522695361 * 20597560957962834108769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F02LogP2 * (q11EdgeS005G001082F02LogY ^ 2)) = N3.frac (50492722201503779576151005653282569746874571528455521390625) (8738711271992445616510251644327328992198478877998753621452125720609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8738711271992445616510251644327328992198478877998753621452125720609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8738711271992445616510251644327328992198478877998753621452125720609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50492722201503779576151005653282569746874571528455521390625 : Int) * 8738711271992445616510251644327328992198478877998753621452125720609 = (50492722201503779576151005653282569746874571528455521390625 : Int) * 8738711271992445616510251644327328992198478877998753621452125720609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F02LogP2 * (q11EdgeS005G001082F02LogY ^ 2)) = q11EdgeS005G001082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 2 q11EdgeS005G001082F02LogP2 q11EdgeS005G001082F02LogP3 q11EdgeS005G001082F02LogP2_exact hBridge19
theorem q11EdgeS005G001082F02LogP4_exact : (q11EdgeS005G001082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082F02LogP4 := by
  have hBridge1 : q11EdgeS005G001082F02LogP4 = N3.frac (1866258134826181916481995946654328699579537204454149976038740078264335562890625) (179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321) := by simp only [q11EdgeS005G001082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F02LogP3 = N3.frac (50492722201503779576151005653282569746874571528455521390625) (8738711271992445616510251644327328992198478877998753621452125720609) := by simp only [q11EdgeS005G001082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge10 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge9.trans hBridge8
  have hInt11 : (8738711271992445616510251644327328992198478877998753621452125720609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50492722201503779576151005653282569746874571528455521390625 : Int) * (36960933248526672225 : Int) * (179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321 : Int) = (1866258134826181916481995946654328699579537204454149976038740078264335562890625 : Int) * 8738711271992445616510251644327328992198478877998753621452125720609 * 20597560957962834108769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F02LogP3 * (q11EdgeS005G001082F02LogY ^ 2)) = N3.frac (1866258134826181916481995946654328699579537204454149976038740078264335562890625) (179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1866258134826181916481995946654328699579537204454149976038740078264335562890625 : Int) * 179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321 = (1866258134826181916481995946654328699579537204454149976038740078264335562890625 : Int) * 179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F02LogP3 * (q11EdgeS005G001082F02LogY ^ 2)) = q11EdgeS005G001082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 3 q11EdgeS005G001082F02LogP3 q11EdgeS005G001082F02LogP4 q11EdgeS005G001082F02LogP3_exact hBridge19
theorem q11EdgeS005G001082F02LogP5_exact : (q11EdgeS005G001082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082F02LogP5 := by
  have hBridge1 : q11EdgeS005G001082F02LogP5 = N3.frac (68978642345830400222089018396305548973075336882651276964888818573114422362289048299054232900390625) (3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849) := by simp only [q11EdgeS005G001082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F02LogP4 = N3.frac (1866258134826181916481995946654328699579537204454149976038740078264335562890625) (179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321) := by simp only [q11EdgeS005G001082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge10 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge9.trans hBridge8
  have hInt11 : (179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1866258134826181916481995946654328699579537204454149976038740078264335562890625 : Int) * (36960933248526672225 : Int) * (3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849 : Int) = (68978642345830400222089018396305548973075336882651276964888818573114422362289048299054232900390625 : Int) * 179996138118901334708935814585514991071719366716969971252340063412875097330616108410920321 * 20597560957962834108769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F02LogP4 * (q11EdgeS005G001082F02LogY ^ 2)) = N3.frac (68978642345830400222089018396305548973075336882651276964888818573114422362289048299054232900390625) (3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68978642345830400222089018396305548973075336882651276964888818573114422362289048299054232900390625 : Int) * 3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849 = (68978642345830400222089018396305548973075336882651276964888818573114422362289048299054232900390625 : Int) * 3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F02LogP4 * (q11EdgeS005G001082F02LogY ^ 2)) = q11EdgeS005G001082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 4 q11EdgeS005G001082F02LogP4 q11EdgeS005G001082F02LogP5 q11EdgeS005G001082F02LogP4_exact hBridge19
theorem q11EdgeS005G001082F02LogP6_exact : (q11EdgeS005G001082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082F02LogP6 := by
  have hBridge1 : q11EdgeS005G001082F02LogP6 = N3.frac (2549514995318232688779514300417301522872680651052282309929826174960654013354167484667927972923978681987316933837890625) (76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881) := by simp only [q11EdgeS005G001082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F02LogP5 = N3.frac (68978642345830400222089018396305548973075336882651276964888818573114422362289048299054232900390625) (3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849) := by simp only [q11EdgeS005G001082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge10 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge9.trans hBridge8
  have hInt11 : (3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68978642345830400222089018396305548973075336882651276964888818573114422362289048299054232900390625 : Int) * (36960933248526672225 : Int) * (76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881 : Int) = (2549514995318232688779514300417301522872680651052282309929826174960654013354167484667927972923978681987316933837890625 : Int) * 3707481427101967976763539488283517498893919772315653857822022948778822671656521814178289607947010749097106394849 * 20597560957962834108769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F02LogP5 * (q11EdgeS005G001082F02LogY ^ 2)) = N3.frac (2549514995318232688779514300417301522872680651052282309929826174960654013354167484667927972923978681987316933837890625) (76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2549514995318232688779514300417301522872680651052282309929826174960654013354167484667927972923978681987316933837890625 : Int) * 76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881 = (2549514995318232688779514300417301522872680651052282309929826174960654013354167484667927972923978681987316933837890625 : Int) * 76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F02LogP5 * (q11EdgeS005G001082F02LogY ^ 2)) = q11EdgeS005G001082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02LogY ^ 2) 5 q11EdgeS005G001082F02LogP5 q11EdgeS005G001082F02LogP6 q11EdgeS005G001082F02LogP5_exact hBridge19
def q11EdgeS005G001082F02LogPositive : QI := ⟨((3141701575997 : Rat) / 1099511627776), ((3141701575999 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082F02LogPositive_exact : logPos q11EdgeS005G001082F02LogArgument q11EdgeS005G001082F02LogK = q11EdgeS005G001082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082F02LogArgument q11EdgeS005G001082F02LogK q11EdgeS005G001082F02LogDown q11EdgeS005G001082F02LogUp q11EdgeS005G001082F02LogY q11EdgeS005G001082F02LogH0 q11EdgeS005G001082F02LogP6 q11EdgeS005G001082F02LogPositive
    q11EdgeS005G001082F02LogDown_exact q11EdgeS005G001082F02LogUp_exact q11EdgeS005G001082F02LogY_exact q11EdgeS005G001082F02LogH0_exact q11EdgeS005G001082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F02LogDown = N3.frac (74799027151) (68719476736) := by simp only [q11EdgeS005G001082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082F02LogUp = N3.frac (1196784434417) (1099511627776) := by simp only [q11EdgeS005G001082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082F02LogY = N3.frac (6079550415) (143518503887) := by simp only [q11EdgeS005G001082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082F02LogH0 = N3.frac (285647009816712017612922628981226060822490248704777497465721518407548494872419965948027192678932621405308446181148) (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373) := by simp only [q11EdgeS005G001082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082F02LogP6 = N3.frac (2549514995318232688779514300417301522872680651052282309929826174960654013354167484667927972923978681987316933837890625) (76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881) := by simp only [q11EdgeS005G001082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (74799027151 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (143518503887 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 143518503887 ≤ (6079550415 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G001082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6079550415 : Int) * (285647009816712017612922628981226060822490248704777497465721518407548494872419965948027192678932621405308446181148 : Int) * (40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851 : Int) = (1736605397074700620614131078385703925282185832846583247200388705509041591134246176033614587682489780221680847183603488576420 : Int) * 143518503887 * 285476069886851534210792540597830847414831822468305347052295767055969345717552179691728299811919827680477192403373 := by decide +kernel
  have hBridge21 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0) = N3.frac (1736605397074700620614131078385703925282185832846583247200388705509041591134246176033614587682489780221680847183603488576420) (40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1736605397074700620614131078385703925282185832846583247200388705509041591134246176033614587682489780221680847183603488576420 : Int) * (40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851 : Int) = (3473210794149401241228262156771407850564371665693166494400777411018083182268492352067229175364979560443361694367206977152840 : Int) * 1 * 40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0)) = N3.frac (3473210794149401241228262156771407850564371665693166494400777411018083182268492352067229175364979560443361694367206977152840) (40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10959801269480970575572248329663752071160054286585079766149759635185502184450648451335008381139567924102585773816750881473765802077661703533634447 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6079550415 : Int) * (2549514995318232688779514300417301522872680651052282309929826174960654013354167484667927972923978681987316933837890625 : Int) * (10959801269480970575572248329663752071160054286585079766149759635185502184450648451335008381139567924102585773816750881473765802077661703533634447 : Int) = (15499904947835684600136062008600440146560737644267373104031033342859906715558744473392407644980083359527145689850675491943359375 : Int) * 143518503887 * 76365074695247826831690307764389439626099091475579184569051858926068252795446927298103045763528946033198316194601363817614207527330881 := by decide +kernel
  have hBridge31 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) = N3.frac (15499904947835684600136062008600440146560737644267373104031033342859906715558744473392407644980083359527145689850675491943359375) (10959801269480970575572248329663752071160054286585079766149759635185502184450648451335008381139567924102585773816750881473765802077661703533634447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (143518503887 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (6079550415 : Int) * (6079550415 : Int) * (20597560957962834108769 : Int) = (36960933248526672225 : Int) * 143518503887 * 143518503887 := by decide +kernel
  have hBridge36 : (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) = N3.frac (36960933248526672225) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G001082F02LogY ^ 2) = (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogY) := pow_two q11EdgeS005G001082F02LogY
  have hBridge38 : (q11EdgeS005G001082F02LogY ^ 2) = N3.frac (36960933248526672225) (20597560957962834108769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 20597560957962834108769 - (36960933248526672225 : Int) * 1) * (20597560957962834108769 : Int) = (20560600024714307436544 : Int) * 1 * 20597560957962834108769 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2)) = N3.frac (20560600024714307436544) (20597560957962834108769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10959801269480970575572248329663752071160054286585079766149759635185502184450648451335008381139567924102585773816750881473765802077661703533634447 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (20597560957962834108769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (10940134645652783676921672054748796475679574900805731902876050847246586078521596949199950201353758826953434749022568706408509748498132423799734272 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (20560600024714307436544 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (15499904947835684600136062008600440146560737644267373104031033342859906715558744473392407644980083359527145689850675491943359375 : Int) * 20597560957962834108769 * (10940134645652783676921672054748796475679574900805731902876050847246586078521596949199950201353758826953434749022568706408509748498132423799734272 : Int) = (15499904947835684600136062008600440146560737644267373104031033342859906715558744473392407644980083359527145689850675491943359375 : Int) * 10959801269480970575572248329663752071160054286585079766149759635185502184450648451335008381139567924102585773816750881473765802077661703533634447 * (20560600024714307436544 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2))) = N3.frac (15499904947835684600136062008600440146560737644267373104031033342859906715558744473392407644980083359527145689850675491943359375) (10940134645652783676921672054748796475679574900805731902876050847246586078521596949199950201353758826953434749022568706408509748498132423799734272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (10940134645652783676921672054748796475679574900805731902876050847246586078521596949199950201353758826953434749022568706408509748498132423799734272 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5470067322826391838460836027374398237839787450402865951438025423623293039260798474599975100676879413476717374511284353204254874249066211899867136 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (15499904947835684600136062008600440146560737644267373104031033342859906715558744473392407644980083359527145689850675491943359375 : Int) * (5470067322826391838460836027374398237839787450402865951438025423623293039260798474599975100676879413476717374511284353204254874249066211899867136 : Int) = (15499904947835684600136062008600440146560737644267373104031033342859906715558744473392407644980083359527145689850675491943359375 : Int) * 1 * 10940134645652783676921672054748796475679574900805731902876050847246586078521596949199950201353758826953434749022568706408509748498132423799734272 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2)))) = N3.frac (15499904947835684600136062008600440146560737644267373104031033342859906715558744473392407644980083359527145689850675491943359375) (5470067322826391838460836027374398237839787450402865951438025423623293039260798474599975100676879413476717374511284353204254874249066211899867136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G001082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G001082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G001082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G001082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1196784434417 : Int) * 68719476736 - (74799027151 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeS005G001082F02LogUp - q11EdgeS005G001082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1196784434416 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (74799027151 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1196784434416 : Int) = (1 : Int) * 1099511627776 * (74799027151 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G001082F02LogUp - q11EdgeS005G001082F02LogDown) / q11EdgeS005G001082F02LogDown) = N3.frac (1) (1196784434416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5470067322826391838460836027374398237839787450402865951438025423623293039260798474599975100676879413476717374511284353204254874249066211899867136 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3473210794149401241228262156771407850564371665693166494400777411018083182268492352067229175364979560443361694367206977152840 : Int) * 5470067322826391838460836027374398237839787450402865951438025423623293039260798474599975100676879413476717374511284353204254874249066211899867136 - (15499904947835684600136062008600440146560737644267373104031033342859906715558744473392407644980083359527145689850675491943359375 : Int) * 40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851) * (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 : Int) = (35705648970013088065971941998435661650520724075929304889619187896447605581414746743543209561660430834092220081162746334043228669365625278406020605 : Int) * 40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851 * 5470067322826391838460836027374398237839787450402865951438025423623293039260798474599975100676879413476717374511284353204254874249066211899867136 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2))))) = N3.frac (35705648970013088065971941998435661650520724075929304889619187896447605581414746743543209561660430834092220081162746334043228669365625278406020605) (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G001082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((35705648970013088065971941998435661650520724075929304889619187896447605581414746743543209561660430834092220081162746334043228669365625278406020605 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472) * (200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000 : Int) = (573876698301026917956779720322579128083098352307645870557585433795843746880973596619895723122534955778995188198619880940521320019041263521956329251532384220944673 : Int) * 421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2))))) + ((q11EdgeS005G001082F02LogK : Rat) * L2.lo)) = N3.frac (573876698301026917956779720322579128083098352307645870557585433795843746880973596619895723122534955778995188198619880940521320019041263521956329251532384220944673) (200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5470067322826391838460836027374398237839787450402865951438025423623293039260798474599975100676879413476717374511284353204254874249066211899867136 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3473210794149401241228262156771407850564371665693166494400777411018083182268492352067229175364979560443361694367206977152840 : Int) * 5470067322826391838460836027374398237839787450402865951438025423623293039260798474599975100676879413476717374511284353204254874249066211899867136 + (15499904947835684600136062008600440146560737644267373104031033342859906715558744473392407644980083359527145689850675491943359375 : Int) * 40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851) * (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 : Int) = (35705648970013090452957303965131090071474273400397087459972785113623063602193881543968843757707079736522997408095583701223664906369651037683364355 : Int) * 40971098445701585562823542715140391778474044814368774885227794036495783089917359305212630458304917157892936131958334772410851 * 5470067322826391838460836027374398237839787450402865951438025423623293039260798474599975100676879413476717374511284353204254874249066211899867136 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2))))) = N3.frac (35705648970013090452957303965131090071474273400397087459972785113623063602193881543968843757707079736522997408095583701223664906369651037683364355) (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1196784434416 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((35705648970013090452957303965131090071474273400397087459972785113623063602193881543968843757707079736522997408095583701223664906369651037683364355 : Int) * 1196784434416 + (1 : Int) * 421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472) * (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 : Int) = (35705648970365029508768273448666435810235047453871434058497889671654342659987827981595053528824218796812103629673862559136020482933899453924422147 : Int) * 421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 * 1196784434416 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2))))) + ((q11EdgeS005G001082F02LogUp - q11EdgeS005G001082F02LogDown) / q11EdgeS005G001082F02LogDown)) = N3.frac (35705648970365029508768273448666435810235047453871434058497889671654342659987827981595053528824218796812103629673862559136020482933899453924422147) (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G001082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((35705648970365029508768273448666435810235047453871434058497889671654342659987827981595053528824218796812103629673862559136020482933899453924422147 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472) * (200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000 : Int) = (573876698301194736715019996747779257995455807024506376532418615324855864167472616752212225800097723710407253647151792353925603907342039887382064745797326577657567 : Int) * 421195183857632171561484374107828664313663633681020678260727957618993564023081482544198082752119714837707237837368895196727625317178098316289769472 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2))))) + ((q11EdgeS005G001082F02LogUp - q11EdgeS005G001082F02LogDown) / q11EdgeS005G001082F02LogDown)) + ((q11EdgeS005G001082F02LogK : Rat) * L2.hi)) = N3.frac (573876698301194736715019996747779257995455807024506376532418615324855864167472616752212225800097723710407253647151792353925603907342039887382064745797326577657567) (200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3141701575997 : Int) * 200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000 ≤ (573876698301026917956779720322579128083098352307645870557585433795843746880973596619895723122534955778995188198619880940521320019041263521956329251532384220944673 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (573876698301026917956779720322579128083098352307645870557585433795843746880973596619895723122534955778995188198619880940521320019041263521956329251532384220944673 : Int) * 1099511627776 < ((3141701575997 : Int)+1) * 200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2))))) + ((q11EdgeS005G001082F02LogK : Rat) * L2.lo))) = N3.frac (3141701575997) 1099511627776 := root129_rdn_cert (3141701575997 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3141701575999 : Int)-1) * 200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000 < (573876698301194736715019996747779257995455807024506376532418615324855864167472616752212225800097723710407253647151792353925603907342039887382064745797326577657567 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (573876698301194736715019996747779257995455807024506376532418615324855864167472616752212225800097723710407253647151792353925603907342039887382064745797326577657567 : Int) * 1099511627776 ≤ (3141701575999 : Int) * 200841514519516073017828166059412319332916085091123904352535227593895704280415288230990449310359818858007067602810332868923008593167351873536000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2))))) + ((q11EdgeS005G001082F02LogUp - q11EdgeS005G001082F02LogDown) / q11EdgeS005G001082F02LogDown)) + ((q11EdgeS005G001082F02LogK : Rat) * L2.hi))) = N3.frac (3141701575999) 1099511627776 := root129_rup_cert (3141701575999 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G001082F02LogPositive.lo = N3.frac (3141701575997) (1099511627776) := by simp only [q11EdgeS005G001082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G001082F02LogPositive.hi = N3.frac (3141701575999) (1099511627776) := by simp only [q11EdgeS005G001082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3141701575997 : Int) * 1099511627776 = (3141701575997 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2))))) + ((q11EdgeS005G001082F02LogK : Rat) * L2.lo))) = q11EdgeS005G001082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3141701575999 : Int) * 1099511627776 = (3141701575999 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F02LogY * q11EdgeS005G001082F02LogP6) / ((1 : Rat) - (q11EdgeS005G001082F02LogY ^ 2))))) + ((q11EdgeS005G001082F02LogUp - q11EdgeS005G001082F02LogDown) / q11EdgeS005G001082F02LogDown)) + ((q11EdgeS005G001082F02LogK : Rat) * L2.hi))) = q11EdgeS005G001082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G001082F02LogValue : QI := ⟨((3141701575997 : Rat) / 1099511627776), ((3141701575999 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082F02LogValue_exact : logI q11EdgeS005G001082F02LogArgument = q11EdgeS005G001082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082F02LogArgument q11EdgeS005G001082F02LogK q11EdgeS005G001082F02LogPositive q11EdgeS005G001082F02LogValue q11EdgeS005G001082F02LogK_exact q11EdgeS005G001082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F02LogArgument = N3.frac (1009150085350248350198343238449957007133603081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (1009150085350248350198343238449957007133603081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082F02LogPositive.lo = N3.frac (3141701575997) (1099511627776) := by simp only [q11EdgeS005G001082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082F02LogPositive.hi = N3.frac (3141701575999) (1099511627776) := by simp only [q11EdgeS005G001082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082F02LogValue.lo = N3.frac (3141701575997) (1099511627776) := by simp only [q11EdgeS005G001082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082F02LogValue.hi = N3.frac (3141701575999) (1099511627776) := by simp only [q11EdgeS005G001082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3141701575997 : Int) * 1099511627776 = (3141701575997 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082F02LogPositive.lo = q11EdgeS005G001082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3141701575999 : Int) * 1099511627776 = (3141701575999 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082F02LogPositive.hi = q11EdgeS005G001082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082F02AtanMagnitude : Rat := ((30670132992853819247741 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082F02AtanReduced : Rat := ((8276051446850000000000 : Rat) / 30670132992853819247741)
def q11EdgeS005G001082F02AtanRatio : Rat := ((2434072794546180752259 : Rat) / 130956583418265276990964)
def q11EdgeS005G001082F02AtanDown : Rat := ((10218239017 : Rat) / 549755813888)
def q11EdgeS005G001082F02AtanUp : Rat := ((20436478035 : Rat) / 1099511627776)
def q11EdgeS005G001082F02AtanIndex : Nat := 1
theorem q11EdgeS005G001082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082F02AtanArgument = q11EdgeS005G001082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082F02AtanArgument = N3.frac (30670132992853819247741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (30670132992853819247741 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082F02AtanMagnitude = N3.frac (30670132992853819247741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30670132992853819247741 : Int) * 8276051446850000000000 = (30670132992853819247741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082F02AtanArgument = q11EdgeS005G001082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082F02AtanMagnitude = q11EdgeS005G001082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G001082F02AtanMagnitude = N3.frac (30670132992853819247741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8276051446850000000000 < (30670132992853819247741 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30670132992853819247741 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30670132992853819247741 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8276051446850000000000 * (30670132992853819247741 : Int) = (8276051446850000000000 : Int) * 1 * (30670132992853819247741 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G001082F02AtanMagnitude) = N3.frac (8276051446850000000000) (30670132992853819247741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G001082F02AtanReduced = N3.frac (8276051446850000000000) (30670132992853819247741) := by simp only [q11EdgeS005G001082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (30670132992853819247741 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (30670132992853819247741 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8276051446850000000000 : Int) * 30670132992853819247741 = (8276051446850000000000 : Int) * 30670132992853819247741 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G001082F02AtanMagnitude) = q11EdgeS005G001082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G001082F02AtanIndex_exact : atIdx q11EdgeS005G001082F02AtanReduced = q11EdgeS005G001082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G001082F02AtanReduced = N3.frac (8276051446850000000000) (30670132992853819247741) := by simp only [q11EdgeS005G001082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (30670132992853819247741 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 30670132992853819247741 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (30670132992853819247741 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8276051446850000000000 : Int) * 8 < (3 : Int) * 30670132992853819247741 := by decide +kernel
  have hBridge25 : q11EdgeS005G001082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G001082F02AtanIndex]
theorem q11EdgeS005G001082F02AtanRatio_exact : (q11EdgeS005G001082F02AtanReduced - (q11EdgeS005G001082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082F02AtanReduced * ((q11EdgeS005G001082F02AtanIndex : Rat) / 4)) = q11EdgeS005G001082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G001082F02AtanReduced = N3.frac (8276051446850000000000) (30670132992853819247741) := by simp only [q11EdgeS005G001082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G001082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G001082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30670132992853819247741 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122680531971415276990964 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8276051446850000000000 : Int) * 4 - (1 : Int) * 30670132992853819247741) * (122680531971415276990964 : Int) = (2434072794546180752259 : Int) * 30670132992853819247741 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082F02AtanReduced - ((q11EdgeS005G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2434072794546180752259) (122680531971415276990964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30670132992853819247741 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30670132992853819247741 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8276051446850000000000 : Int) * (1 : Int) * (30670132992853819247741 : Int) = (2069012861712500000000 : Int) * 30670132992853819247741 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F02AtanReduced * ((q11EdgeS005G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2069012861712500000000) (30670132992853819247741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (30670132992853819247741 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30670132992853819247741 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 30670132992853819247741 + (2069012861712500000000 : Int) * 1) * (30670132992853819247741 : Int) = (32739145854566319247741 : Int) * 1 * 30670132992853819247741 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082F02AtanReduced * ((q11EdgeS005G001082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (32739145854566319247741) (30670132992853819247741) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (122680531971415276990964 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (30670132992853819247741 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (130956583418265276990964 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32739145854566319247741 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2434072794546180752259 : Int) * 30670132992853819247741 * (130956583418265276990964 : Int) = (2434072794546180752259 : Int) * 122680531971415276990964 * (32739145854566319247741 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082F02AtanReduced - ((q11EdgeS005G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082F02AtanReduced * ((q11EdgeS005G001082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2434072794546180752259) (130956583418265276990964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082F02AtanRatio = N3.frac (2434072794546180752259) (130956583418265276990964) := by simp only [q11EdgeS005G001082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (130956583418265276990964 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (130956583418265276990964 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2434072794546180752259 : Int) * 130956583418265276990964 = (2434072794546180752259 : Int) * 130956583418265276990964 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082F02AtanReduced - ((q11EdgeS005G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082F02AtanReduced * ((q11EdgeS005G001082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082F02AtanDown_exact : rdn q11EdgeS005G001082F02AtanRatio = q11EdgeS005G001082F02AtanDown := by
  have hBridge1 : q11EdgeS005G001082F02AtanRatio = N3.frac (2434072794546180752259) (130956583418265276990964) := by simp only [q11EdgeS005G001082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (130956583418265276990964 : Nat) := by decide +kernel
  have hInt3 : (20436478034 : Int) * 130956583418265276990964 ≤ (2434072794546180752259 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2434072794546180752259 : Int) * 1099511627776 < ((20436478034 : Int)+1) * 130956583418265276990964 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082F02AtanRatio) = N3.frac (20436478034) 1099511627776 := root129_rdn_cert (20436478034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (20436478034 : Int) * 549755813888 = (10218239017 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082F02AtanRatio) = q11EdgeS005G001082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082F02AtanUp_exact : rup q11EdgeS005G001082F02AtanRatio = q11EdgeS005G001082F02AtanUp := by
  have hBridge1 : q11EdgeS005G001082F02AtanRatio = N3.frac (2434072794546180752259) (130956583418265276990964) := by simp only [q11EdgeS005G001082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (130956583418265276990964 : Nat) := by decide +kernel
  have hInt3 : ((20436478035 : Int)-1) * 130956583418265276990964 < (2434072794546180752259 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2434072794546180752259 : Int) * 1099511627776 ≤ (20436478035 : Int) * 130956583418265276990964 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082F02AtanRatio) = N3.frac (20436478035) 1099511627776 := root129_rup_cert (20436478035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082F02AtanUp = N3.frac (20436478035) (1099511627776) := by simp only [q11EdgeS005G001082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (20436478035 : Int) * 1099511627776 = (20436478035 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082F02AtanRatio) = q11EdgeS005G001082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082F02AtanH0 : Rat := ((1248111840442237204210139339705767127326366391816555426279929343355617001869285426235752272436842136360087441319901073731 : Rat) / (495 * 2 ^ 390))
def q11EdgeS005G001082F02AtanH1 : Rat := ((1376425095974091093695802447749606248469624528628310798235576690058190965471840614705527334693741 : Rat) / (495 * 2 ^ 312))
def q11EdgeS005G001082F02AtanH2 : Rat := ((2732417301832503906194596280963429849991911458847278741484279861532568291 : Rat) / (495 * 2 ^ 234))
def q11EdgeS005G001082F02AtanH3 : Rat := ((9040612200817270207640839383197824135750416013855 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G001082F02AtanH4 : Rat := ((3323606292262753360305383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G001082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082F02AtanP1 : Rat := ((104412408608541126289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G001082F02AtanP2 : Rat := ((10901951071436953096055490209084646911521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G001082F02AtanP3 : Rat := ((1138298969901197876702022769079025074940053683842874670075569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G001082F02AtanP4 : Rat := ((118852537164005329588228762728873239106743943129398135868662174695408044002533441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G001082F02AtanP5 : Rat := ((12409679674529944215229646749401693889508370207485074404251094266676949585670161289068099755526730449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G001082F02AtanP6 : Rat := ((1295724544878128189641960889486592877946969405924808969162761985138661058938725256118576217168546762996253291880170673761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G001082F02AtanH6_exact : hsum (-q11EdgeS005G001082F02AtanDown ^ 2) 6 0 = q11EdgeS005G001082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge8 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (-104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082F02AtanH5_exact : hsum (-q11EdgeS005G001082F02AtanDown ^ 2) 5 1 = q11EdgeS005G001082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge8 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (-104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-104412408608541126289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH6)) = q11EdgeS005G001082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F02AtanDown ^ 2) 5 0 q11EdgeS005G001082F02AtanH6 q11EdgeS005G001082F02AtanH5 q11EdgeS005G001082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_75dafc02ea3d94a7 : q11EdgeS005G001082F02AtanH4 = N3.frac (3323606292262753360305383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanH4_exact : hsum (-q11EdgeS005G001082F02AtanDown ^ 2) 4 2 = q11EdgeS005G001082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge8 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (-104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F02AtanH4 = N3.frac (3323606292262753360305383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75dafc02ea3d94a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-104412408608541126289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-104412408608541126289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH5) = N3.frac (-104412408608541126289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-104412408608541126289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323606292262753360305383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH5)) = N3.frac (3323606292262753360305383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323606292262753360305383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323606292262753360305383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH5)) = q11EdgeS005G001082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F02AtanDown ^ 2) 4 1 q11EdgeS005G001082F02AtanH5 q11EdgeS005G001082F02AtanH4 q11EdgeS005G001082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b766791c5a435102 : q11EdgeS005G001082F02AtanH3 = N3.frac (9040612200817270207640839383197824135750416013855) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanH3_exact : hsum (-q11EdgeS005G001082F02AtanDown ^ 2) 3 3 = q11EdgeS005G001082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge8 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (-104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F02AtanH3 = N3.frac (9040612200817270207640839383197824135750416013855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b766791c5a435102
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F02AtanH4 = N3.frac (3323606292262753360305383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75dafc02ea3d94a7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-104412408608541126289 : Int) * (3323606292262753360305383 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-347025738241656963494359890596721195809513687 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH4) = N3.frac (-347025738241656963494359890596721195809513687) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-347025738241656963494359890596721195809513687 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040612200817270207640839383197824135750416013855 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH4)) = N3.frac (9040612200817270207640839383197824135750416013855) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040612200817270207640839383197824135750416013855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040612200817270207640839383197824135750416013855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH4)) = q11EdgeS005G001082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F02AtanDown ^ 2) 3 2 q11EdgeS005G001082F02AtanH4 q11EdgeS005G001082F02AtanH3 q11EdgeS005G001082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e09a7a64961047c2 : q11EdgeS005G001082F02AtanH2 = N3.frac (2732417301832503906194596280963429849991911458847278741484279861532568291) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanH2_exact : hsum (-q11EdgeS005G001082F02AtanDown ^ 2) 2 4 = q11EdgeS005G001082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge8 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (-104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F02AtanH2 = N3.frac (2732417301832503906194596280963429849991911458847278741484279861532568291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e09a7a64961047c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F02AtanH3 = N3.frac (9040612200817270207640839383197824135750416013855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b766791c5a435102
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-104412408608541126289 : Int) * (9040612200817270207640839383197824135750416013855 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-134850299311870725913408099654445835745538826438866872015946218390585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH3) = N3.frac (-134850299311870725913408099654445835745538826438866872015946218390585) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-134850299311870725913408099654445835745538826438866872015946218390585 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732417301832503906194596280963429849991911458847278741484279861532568291 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH3)) = N3.frac (2732417301832503906194596280963429849991911458847278741484279861532568291) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732417301832503906194596280963429849991911458847278741484279861532568291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732417301832503906194596280963429849991911458847278741484279861532568291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH3)) = q11EdgeS005G001082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F02AtanDown ^ 2) 2 3 q11EdgeS005G001082F02AtanH3 q11EdgeS005G001082F02AtanH2 q11EdgeS005G001082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_266dd19b9874b7ef : q11EdgeS005G001082F02AtanH1 = N3.frac (1376425095974091093695802447749606248469624528628310798235576690058190965471840614705527334693741) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanH1_exact : hsum (-q11EdgeS005G001082F02AtanDown ^ 2) 1 5 = q11EdgeS005G001082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge8 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (-104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F02AtanH1 = N3.frac (1376425095974091093695802447749606248469624528628310798235576690058190965471840614705527334693741) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_266dd19b9874b7ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F02AtanH2 = N3.frac (2732417301832503906194596280963429849991911458847278741484279861532568291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e09a7a64961047c2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-104412408608541126289 : Int) * (2732417301832503906194596280963429849991911458847278741484279861532568291 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-285298271807982847863886304987887895399870546875557394352471233474092160212864801459947902099 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH2) = N3.frac (-285298271807982847863886304987887895399870546875557394352471233474092160212864801459947902099) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-285298271807982847863886304987887895399870546875557394352471233474092160212864801459947902099 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376425095974091093695802447749606248469624528628310798235576690058190965471840614705527334693741 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH2)) = N3.frac (1376425095974091093695802447749606248469624528628310798235576690058190965471840614705527334693741) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376425095974091093695802447749606248469624528628310798235576690058190965471840614705527334693741 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376425095974091093695802447749606248469624528628310798235576690058190965471840614705527334693741 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH2)) = q11EdgeS005G001082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F02AtanDown ^ 2) 1 4 q11EdgeS005G001082F02AtanH2 q11EdgeS005G001082F02AtanH1 q11EdgeS005G001082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e30f7003fa4936d : q11EdgeS005G001082F02AtanH0 = N3.frac (1248111840442237204210139339705767127326366391816555426279929343355617001869285426235752272436842136360087441319901073731) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanH0_exact : hsum (-q11EdgeS005G001082F02AtanDown ^ 2) 0 6 = q11EdgeS005G001082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge8 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (-104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F02AtanH0 = N3.frac (1248111840442237204210139339705767127326366391816555426279929343355617001869285426235752272436842136360087441319901073731) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e30f7003fa4936d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F02AtanH1 = N3.frac (1376425095974091093695802447749606248469624528628310798235576690058190965471840614705527334693741) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_266dd19b9874b7ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-104412408608541126289 : Int) * (1376425095974091093695802447749606248469624528628310798235576690058190965471840614705527334693741 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-143715859539897234860650666782558018559748271789924160672591690887463851746205933851682517911991140666533413018857149 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH1) = N3.frac (-143715859539897234860650666782558018559748271789924160672591690887463851746205933851682517911991140666533413018857149) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-143715859539897234860650666782558018559748271789924160672591690887463851746205933851682517911991140666533413018857149 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1248111840442237204210139339705767127326366391816555426279929343355617001869285426235752272436842136360087441319901073731 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH1)) = N3.frac (1248111840442237204210139339705767127326366391816555426279929343355617001869285426235752272436842136360087441319901073731) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1248111840442237204210139339705767127326366391816555426279929343355617001869285426235752272436842136360087441319901073731 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1248111840442237204210139339705767127326366391816555426279929343355617001869285426235752272436842136360087441319901073731 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082F02AtanDown ^ 2)) * q11EdgeS005G001082F02AtanH1)) = q11EdgeS005G001082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F02AtanDown ^ 2) 0 5 q11EdgeS005G001082F02AtanH1 q11EdgeS005G001082F02AtanH0 q11EdgeS005G001082F02AtanH1_exact hBridge33
theorem q11EdgeS005G001082F02AtanP0_exact : (q11EdgeS005G001082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G001082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_643f8941d1f5da7e : q11EdgeS005G001082F02AtanP1 = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanP1_exact : (q11EdgeS005G001082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G001082F02AtanP1 = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_643f8941d1f5da7e
  have hBridge2 : q11EdgeS005G001082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge10 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (104412408608541126289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F02AtanP0 * (q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104412408608541126289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (104412408608541126289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F02AtanP0 * (q11EdgeS005G001082F02AtanDown ^ 2)) = q11EdgeS005G001082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02AtanDown ^ 2) 0 q11EdgeS005G001082F02AtanP0 q11EdgeS005G001082F02AtanP1 q11EdgeS005G001082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aacf763e8280bd5f : q11EdgeS005G001082F02AtanP2 = N3.frac (10901951071436953096055490209084646911521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanP2_exact : (q11EdgeS005G001082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G001082F02AtanP2 = N3.frac (10901951071436953096055490209084646911521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aacf763e8280bd5f
  have hBridge2 : q11EdgeS005G001082F02AtanP1 = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_643f8941d1f5da7e
  have hBridge3 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge10 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104412408608541126289 : Int) * (104412408608541126289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10901951071436953096055490209084646911521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F02AtanP1 * (q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (10901951071436953096055490209084646911521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10901951071436953096055490209084646911521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10901951071436953096055490209084646911521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F02AtanP1 * (q11EdgeS005G001082F02AtanDown ^ 2)) = q11EdgeS005G001082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02AtanDown ^ 2) 1 q11EdgeS005G001082F02AtanP1 q11EdgeS005G001082F02AtanP2 q11EdgeS005G001082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a276724c67c254f7 : q11EdgeS005G001082F02AtanP3 = N3.frac (1138298969901197876702022769079025074940053683842874670075569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanP3_exact : (q11EdgeS005G001082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G001082F02AtanP3 = N3.frac (1138298969901197876702022769079025074940053683842874670075569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a276724c67c254f7
  have hBridge2 : q11EdgeS005G001082F02AtanP2 = N3.frac (10901951071436953096055490209084646911521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aacf763e8280bd5f
  have hBridge3 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge10 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10901951071436953096055490209084646911521 : Int) * (104412408608541126289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1138298969901197876702022769079025074940053683842874670075569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F02AtanP2 * (q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (1138298969901197876702022769079025074940053683842874670075569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1138298969901197876702022769079025074940053683842874670075569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1138298969901197876702022769079025074940053683842874670075569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F02AtanP2 * (q11EdgeS005G001082F02AtanDown ^ 2)) = q11EdgeS005G001082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02AtanDown ^ 2) 2 q11EdgeS005G001082F02AtanP2 q11EdgeS005G001082F02AtanP3 q11EdgeS005G001082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e265a77c0a1fbf93 : q11EdgeS005G001082F02AtanP4 = N3.frac (118852537164005329588228762728873239106743943129398135868662174695408044002533441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanP4_exact : (q11EdgeS005G001082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G001082F02AtanP4 = N3.frac (118852537164005329588228762728873239106743943129398135868662174695408044002533441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e265a77c0a1fbf93
  have hBridge2 : q11EdgeS005G001082F02AtanP3 = N3.frac (1138298969901197876702022769079025074940053683842874670075569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a276724c67c254f7
  have hBridge3 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge10 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1138298969901197876702022769079025074940053683842874670075569 : Int) * (104412408608541126289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (118852537164005329588228762728873239106743943129398135868662174695408044002533441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F02AtanP3 * (q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (118852537164005329588228762728873239106743943129398135868662174695408044002533441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118852537164005329588228762728873239106743943129398135868662174695408044002533441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (118852537164005329588228762728873239106743943129398135868662174695408044002533441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F02AtanP3 * (q11EdgeS005G001082F02AtanDown ^ 2)) = q11EdgeS005G001082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02AtanDown ^ 2) 3 q11EdgeS005G001082F02AtanP3 q11EdgeS005G001082F02AtanP4 q11EdgeS005G001082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b0496cc326612b2 : q11EdgeS005G001082F02AtanP5 = N3.frac (12409679674529944215229646749401693889508370207485074404251094266676949585670161289068099755526730449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanP5_exact : (q11EdgeS005G001082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G001082F02AtanP5 = N3.frac (12409679674529944215229646749401693889508370207485074404251094266676949585670161289068099755526730449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b0496cc326612b2
  have hBridge2 : q11EdgeS005G001082F02AtanP4 = N3.frac (118852537164005329588228762728873239106743943129398135868662174695408044002533441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e265a77c0a1fbf93
  have hBridge3 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge10 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118852537164005329588228762728873239106743943129398135868662174695408044002533441 : Int) * (104412408608541126289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12409679674529944215229646749401693889508370207485074404251094266676949585670161289068099755526730449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F02AtanP4 * (q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (12409679674529944215229646749401693889508370207485074404251094266676949585670161289068099755526730449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12409679674529944215229646749401693889508370207485074404251094266676949585670161289068099755526730449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12409679674529944215229646749401693889508370207485074404251094266676949585670161289068099755526730449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F02AtanP4 * (q11EdgeS005G001082F02AtanDown ^ 2)) = q11EdgeS005G001082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02AtanDown ^ 2) 4 q11EdgeS005G001082F02AtanP4 q11EdgeS005G001082F02AtanP5 q11EdgeS005G001082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_03317bba1078307a : q11EdgeS005G001082F02AtanP6 = N3.frac (1295724544878128189641960889486592877946969405924808969162761985138661058938725256118576217168546762996253291880170673761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanP6_exact : (q11EdgeS005G001082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G001082F02AtanP6 = N3.frac (1295724544878128189641960889486592877946969405924808969162761985138661058938725256118576217168546762996253291880170673761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_03317bba1078307a
  have hBridge2 : q11EdgeS005G001082F02AtanP5 = N3.frac (12409679674529944215229646749401693889508370207485074404251094266676949585670161289068099755526730449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b0496cc326612b2
  have hBridge3 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10218239017 : Int) * (10218239017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104412408608541126289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F02AtanDown ^ 2) = (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanDown) := pow_two q11EdgeS005G001082F02AtanDown
  have hBridge10 : (q11EdgeS005G001082F02AtanDown ^ 2) = N3.frac (104412408608541126289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12409679674529944215229646749401693889508370207485074404251094266676949585670161289068099755526730449 : Int) * (104412408608541126289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1295724544878128189641960889486592877946969405924808969162761985138661058938725256118576217168546762996253291880170673761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F02AtanP5 * (q11EdgeS005G001082F02AtanDown ^ 2)) = N3.frac (1295724544878128189641960889486592877946969405924808969162761985138661058938725256118576217168546762996253291880170673761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1295724544878128189641960889486592877946969405924808969162761985138661058938725256118576217168546762996253291880170673761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1295724544878128189641960889486592877946969405924808969162761985138661058938725256118576217168546762996253291880170673761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F02AtanP5 * (q11EdgeS005G001082F02AtanDown ^ 2)) = q11EdgeS005G001082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F02AtanDown ^ 2) 5 q11EdgeS005G001082F02AtanP5 q11EdgeS005G001082F02AtanP6 q11EdgeS005G001082F02AtanP5_exact hBridge19
def q11EdgeS005G001082F02AtanSeries : QI := ⟨((50108635241374364864432017144404961471450093762191912469105197823369190756037228087252842912377287328416877783303056000506910120915282309850798613416955929 : Rat) / (6435 * 2 ^ 507)), ((50108635243826568468117416028130726317454208242224883364481521397593638230455931203090436662242856300145183516246748338278834751458511238247467185588875239 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G001082F02AtanShifted : QI := ⟨((67770630674329764805909736733923980530645628674196315669141416814846567780288385553208426910398108322969081692820031163003847275488577352564342001957419574946324310571721 : Rat) / (613689422607421875 * 2 ^ 507)), ((67770630674563625165967362660470988388634848593305553782046149615825605130563606231917880561894115636359890709261156442439578144639464487781475782619512648896169746974007 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G001082F02AtanPositive : QI := ⟨((336131660383969036140759908333275496979135673413040821739155411605446317898605995689967686327403585108036677824462565209524519502189010948307805955288811572356008680274633 : Rat) / (613689422607421875 * 2 ^ 507)), ((336131660384202896502103195182784643077697090335268077463419647065500496967651051570929253075815124694417833706389359022362713494652938187098201030254662733726396662760759 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G001082F02AtanValue : QI := ⟨((1437317812399 : Rat) / 1099511627776), ((1437317812401 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d03f35015fd4ca9f : q11EdgeS005G001082F02AtanSeries.lo = N3.frac (50108635241374364864432017144404961471450093762191912469105197823369190756037228087252842912377287328416877783303056000506910120915282309850798613416955929) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec0b3d14f4ff937c : q11EdgeS005G001082F02AtanSeries.hi = N3.frac (50108635243826568468117416028130726317454208242224883364481521397593638230455931203090436662242856300145183516246748338278834751458511238247467185588875239) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanSeries_exact : atser q11EdgeS005G001082F02AtanRatio = q11EdgeS005G001082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082F02AtanRatio q11EdgeS005G001082F02AtanDown q11EdgeS005G001082F02AtanUp q11EdgeS005G001082F02AtanH0 q11EdgeS005G001082F02AtanP6 q11EdgeS005G001082F02AtanSeries
    q11EdgeS005G001082F02AtanDown_exact q11EdgeS005G001082F02AtanUp_exact q11EdgeS005G001082F02AtanH0_exact q11EdgeS005G001082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F02AtanDown = N3.frac (10218239017) (549755813888) := by simp only [q11EdgeS005G001082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082F02AtanUp = N3.frac (20436478035) (1099511627776) := by simp only [q11EdgeS005G001082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082F02AtanH0 = N3.frac (1248111840442237204210139339705767127326366391816555426279929343355617001869285426235752272436842136360087441319901073731) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e30f7003fa4936d
  have hBridge7 : q11EdgeS005G001082F02AtanP6 = N3.frac (1295724544878128189641960889486592877946969405924808969162761985138661058938725256118576217168546762996253291880170673761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_03317bba1078307a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (10218239017 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G001082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (10218239017 : Int) * (1248111840442237204210139339705767127326366391816555426279929343355617001869285426235752272436842136360087441319901073731 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (12753505105586546734829042467988086960362283957697436163356641180279555354609294276271639310560553986024279854426711130178297962427 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanH0) = N3.frac (12753505105586546734829042467988086960362283957697436163356641180279555354609294276271639310560553986024279854426711130178297962427) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10218239017 : Int) * (1295724544878128189641960889486592877946969405924808969162761985138661058938725256118576217168546762996253291880170673761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13240023099758256977327060021339928443832041640526193976970484340028240587586219024314153480759909798837367211904649267243828332937 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanP6) = N3.frac (13240023099758256977327060021339928443832041640526193976970484340028240587586219024314153480759909798837367211904649267243828332937) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (13240023099758256977327060021339928443832041640526193976970484340028240587586219024314153480759909798837367211904649267243828332937 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13240023099758256977327060021339928443832041640526193976970484340028240587586219024314153480759909798837367211904649267243828332937 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanP6) / (13 : Rat)) = N3.frac (13240023099758256977327060021339928443832041640526193976970484340028240587586219024314153480759909798837367211904649267243828332937) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((12753505105586546734829042467988086960362283957697436163356641180279555354609294276271639310560553986024279854426711130178297962427 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13240023099758256977327060021339928443832041640526193976970484340028240587586219024314153480759909798837367211904649267243828332937 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (50108635241374364864432017144404961471450093762191912469105197823369190756037228087252842912377287328416877783303056000506910120915282309850798613416955929 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanH0) - ((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanP6) / (13 : Rat))) = N3.frac (50108635241374364864432017144404961471450093762191912469105197823369190756037228087252842912377287328416877783303056000506910120915282309850798613416955929) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((12753505105586546734829042467988086960362283957697436163356641180279555354609294276271639310560553986024279854426711130178297962427 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13240023099758256977327060021339928443832041640526193976970484340028240587586219024314153480759909798837367211904649267243828332937 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (50108635241374364864445124767273722145857647551613038998264591544593311688074428866749470870558997685250948795249008311207759114455067912625370003466563559 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanH0) + ((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanP6) / (13 : Rat))) = N3.frac (50108635241374364864445124767273722145857647551613038998264591544593311688074428866749470870558997685250948795249008311207759114455067912625370003466563559) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((20436478035 : Int) * 549755813888 - (10218239017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082F02AtanUp - q11EdgeS005G001082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((50108635241374364864445124767273722145857647551613038998264591544593311688074428866749470870558997685250948795249008311207759114455067912625370003466563559 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (50108635243826568468117416028130726317454208242224883364481521397593638230455931203090436662242856300145183516246748338278834751458511238247467185588875239 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanH0) + ((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G001082F02AtanUp - q11EdgeS005G001082F02AtanDown)) = N3.frac (50108635243826568468117416028130726317454208242224883364481521397593638230455931203090436662242856300145183516246748338278834751458511238247467185588875239) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G001082F02AtanSeries.lo = N3.frac (50108635241374364864432017144404961471450093762191912469105197823369190756037228087252842912377287328416877783303056000506910120915282309850798613416955929) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d03f35015fd4ca9f
  have hBridge52 : q11EdgeS005G001082F02AtanSeries.hi = N3.frac (50108635243826568468117416028130726317454208242224883364481521397593638230455931203090436662242856300145183516246748338278834751458511238247467185588875239) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec0b3d14f4ff937c
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (50108635241374364864432017144404961471450093762191912469105197823369190756037228087252842912377287328416877783303056000506910120915282309850798613416955929 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (50108635241374364864432017144404961471450093762191912469105197823369190756037228087252842912377287328416877783303056000506910120915282309850798613416955929 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanH0) - ((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanP6) / (13 : Rat))) = q11EdgeS005G001082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (50108635243826568468117416028130726317454208242224883364481521397593638230455931203090436662242856300145183516246748338278834751458511238247467185588875239 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (50108635243826568468117416028130726317454208242224883364481521397593638230455931203090436662242856300145183516246748338278834751458511238247467185588875239 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanH0) + ((q11EdgeS005G001082F02AtanDown * q11EdgeS005G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G001082F02AtanUp - q11EdgeS005G001082F02AtanDown)) = q11EdgeS005G001082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c639d6574c1adc85 : q11EdgeS005G001082F02AtanShifted.lo = N3.frac (67770630674329764805909736733923980530645628674196315669141416814846567780288385553208426910398108322969081692820031163003847275488577352564342001957419574946324310571721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_142a0e7578e65ab4 : q11EdgeS005G001082F02AtanShifted.hi = N3.frac (67770630674563625165967362660470988388634848593305553782046149615825605130563606231917880561894115636359890709261156442439578144639464487781475782619512648896169746974007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanShifted_exact : atanS q11EdgeS005G001082F02AtanReduced = q11EdgeS005G001082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082F02AtanReduced q11EdgeS005G001082F02AtanRatio q11EdgeS005G001082F02AtanIndex q11EdgeS005G001082F02AtanSeries q11EdgeS005G001082F02AtanShifted
    q11EdgeS005G001082F02AtanIndex_exact q11EdgeS005G001082F02AtanRatio_exact q11EdgeS005G001082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082F02AtanSeries.lo = N3.frac (50108635241374364864432017144404961471450093762191912469105197823369190756037228087252842912377287328416877783303056000506910120915282309850798613416955929) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d03f35015fd4ca9f
  have hBridge9 : q11EdgeS005G001082F02AtanSeries.hi = N3.frac (50108635243826568468117416028130726317454208242224883364481521397593638230455931203090436662242856300145183516246748338278834751458511238247467185588875239) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec0b3d14f4ff937c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (50108635241374364864432017144404961471450093762191912469105197823369190756037228087252842912377287328416877783303056000506910120915282309850798613416955929 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (67770630674329764805909736733923980530645628674196315669141416814846567780288385553208426910398108322969081692820031163003847275488577352564342001957419574946324310571721 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G001082F02AtanSeries.lo) = N3.frac (67770630674329764805909736733923980530645628674196315669141416814846567780288385553208426910398108322969081692820031163003847275488577352564342001957419574946324310571721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (50108635243826568468117416028130726317454208242224883364481521397593638230455931203090436662242856300145183516246748338278834751458511238247467185588875239 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (67770630674563625165967362660470988388634848593305553782046149615825605130563606231917880561894115636359890709261156442439578144639464487781475782619512648896169746974007 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G001082F02AtanSeries.hi) = N3.frac (67770630674563625165967362660470988388634848593305553782046149615825605130563606231917880561894115636359890709261156442439578144639464487781475782619512648896169746974007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082F02AtanShifted.lo = N3.frac (67770630674329764805909736733923980530645628674196315669141416814846567780288385553208426910398108322969081692820031163003847275488577352564342001957419574946324310571721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c639d6574c1adc85
  have hBridge21 : q11EdgeS005G001082F02AtanShifted.hi = N3.frac (67770630674563625165967362660470988388634848593305553782046149615825605130563606231917880561894115636359890709261156442439578144639464487781475782619512648896169746974007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_142a0e7578e65ab4
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (67770630674329764805909736733923980530645628674196315669141416814846567780288385553208426910398108322969081692820031163003847275488577352564342001957419574946324310571721 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (67770630674329764805909736733923980530645628674196315669141416814846567780288385553208426910398108322969081692820031163003847275488577352564342001957419574946324310571721 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G001082F02AtanSeries.lo) = q11EdgeS005G001082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (67770630674563625165967362660470988388634848593305553782046149615825605130563606231917880561894115636359890709261156442439578144639464487781475782619512648896169746974007 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (67770630674563625165967362660470988388634848593305553782046149615825605130563606231917880561894115636359890709261156442439578144639464487781475782619512648896169746974007 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G001082F02AtanSeries.hi) = q11EdgeS005G001082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b93e73d847c7dc2c : q11EdgeS005G001082F02AtanPositive.lo = N3.frac (336131660383969036140759908333275496979135673413040821739155411605446317898605995689967686327403585108036677824462565209524519502189010948307805955288811572356008680274633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4305423a8898c20a : q11EdgeS005G001082F02AtanPositive.hi = N3.frac (336131660384202896502103195182784643077697090335268077463419647065500496967651051570929253075815124694417833706389359022362713494652938187098201030254662733726396662760759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F02AtanPositive_exact : atanP q11EdgeS005G001082F02AtanMagnitude = q11EdgeS005G001082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082F02AtanMagnitude q11EdgeS005G001082F02AtanReduced q11EdgeS005G001082F02AtanShifted q11EdgeS005G001082F02AtanPositive
    q11EdgeS005G001082F02AtanReduced_exact q11EdgeS005G001082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F02AtanMagnitude = N3.frac (30670132992853819247741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8276051446850000000000 < (30670132992853819247741 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G001082F02AtanShifted.lo = N3.frac (67770630674329764805909736733923980530645628674196315669141416814846567780288385553208426910398108322969081692820031163003847275488577352564342001957419574946324310571721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c639d6574c1adc85
  have hBridge24 : q11EdgeS005G001082F02AtanShifted.hi = N3.frac (67770630674563625165967362660470988388634848593305553782046149615825605130563606231917880561894115636359890709261156442439578144639464487781475782619512648896169746974007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_142a0e7578e65ab4
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (67770630674563625165967362660470988388634848593305553782046149615825605130563606231917880561894115636359890709261156442439578144639464487781475782619512648896169746974007 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (336131660383969036140759908333275496979135673413040821739155411605446317898605995689967686327403585108036677824462565209524519502189010948307805955288811572356008680274633 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082F02AtanShifted.hi) = N3.frac (336131660383969036140759908333275496979135673413040821739155411605446317898605995689967686327403585108036677824462565209524519502189010948307805955288811572356008680274633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (67770630674329764805909736733923980530645628674196315669141416814846567780288385553208426910398108322969081692820031163003847275488577352564342001957419574946324310571721 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (336131660384202896502103195182784643077697090335268077463419647065500496967651051570929253075815124694417833706389359022362713494652938187098201030254662733726396662760759 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082F02AtanShifted.lo) = N3.frac (336131660384202896502103195182784643077697090335268077463419647065500496967651051570929253075815124694417833706389359022362713494652938187098201030254662733726396662760759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G001082F02AtanPositive.lo = N3.frac (336131660383969036140759908333275496979135673413040821739155411605446317898605995689967686327403585108036677824462565209524519502189010948307805955288811572356008680274633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b93e73d847c7dc2c
  have hBridge46 : q11EdgeS005G001082F02AtanPositive.hi = N3.frac (336131660384202896502103195182784643077697090335268077463419647065500496967651051570929253075815124694417833706389359022362713494652938187098201030254662733726396662760759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4305423a8898c20a
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (336131660383969036140759908333275496979135673413040821739155411605446317898605995689967686327403585108036677824462565209524519502189010948307805955288811572356008680274633 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (336131660383969036140759908333275496979135673413040821739155411605446317898605995689967686327403585108036677824462565209524519502189010948307805955288811572356008680274633 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082F02AtanShifted.hi) = q11EdgeS005G001082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (336131660384202896502103195182784643077697090335268077463419647065500496967651051570929253075815124694417833706389359022362713494652938187098201030254662733726396662760759 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (336131660384202896502103195182784643077697090335268077463419647065500496967651051570929253075815124694417833706389359022362713494652938187098201030254662733726396662760759 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082F02AtanShifted.lo) = q11EdgeS005G001082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G001082F02AtanValue_exact : atanI q11EdgeS005G001082F02AtanArgument = q11EdgeS005G001082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082F02AtanArgument q11EdgeS005G001082F02AtanMagnitude q11EdgeS005G001082F02AtanPositive q11EdgeS005G001082F02AtanValue
    q11EdgeS005G001082F02AtanMagnitude_exact q11EdgeS005G001082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F02AtanArgument = N3.frac (30670132992853819247741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (30670132992853819247741 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082F02AtanPositive.lo = N3.frac (336131660383969036140759908333275496979135673413040821739155411605446317898605995689967686327403585108036677824462565209524519502189010948307805955288811572356008680274633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b93e73d847c7dc2c
  have hBridge10 : q11EdgeS005G001082F02AtanPositive.hi = N3.frac (336131660384202896502103195182784643077697090335268077463419647065500496967651051570929253075815124694417833706389359022362713494652938187098201030254662733726396662760759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4305423a8898c20a
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1437317812399 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (336131660383969036140759908333275496979135673413040821739155411605446317898605995689967686327403585108036677824462565209524519502189010948307805955288811572356008680274633 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63447494178103364549717753225688127421199539723331831593779552927857822515724877870532514623769126572561678285589625096717819833718504400637239015269107423147272551006208 rfl
  have hInt13 : (336131660383969036140759908333275496979135673413040821739155411605446317898605995689967686327403585108036677824462565209524519502189010948307805955288811572356008680274633 : Int) * 1099511627776 < ((1437317812399 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 193684690414324283564721647397915394850700992091696512160187487522564796867381576727536858473364580107930946377018395617934439027033113083471270201498892576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS005G001082F02AtanPositive.lo) = N3.frac (1437317812399) 1099511627776 := root129_rdn_cert (1437317812399 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1437317812401 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (336131660384202896502103195182784643077697090335268077463419647065500496967651051570929253075815124694417833706389359022362713494652938187098201030254662733726396662760759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63447496158516586269174326031147857216380944687486838464123165834552888693552366913710494490841884801794978045429767540142476257019225066365287850196448891136250147241983 rfl
  have hInt17 : (336131660384202896502103195182784643077697090335268077463419647065500496967651051570929253075815124694417833706389359022362713494652938187098201030254662733726396662760759 : Int) * 1099511627776 ≤ (1437317812401 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 193684688433911061845265074592455665055519587127541505289843874615869730689554087684358878606291821878697646617178253174509782603732392417743221366571551108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS005G001082F02AtanPositive.hi) = N3.frac (1437317812401) 1099511627776 := root129_rup_cert (1437317812401 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082F02AtanValue.lo = N3.frac (1437317812399) (1099511627776) := by simp only [q11EdgeS005G001082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082F02AtanValue.hi = N3.frac (1437317812401) (1099511627776) := by simp only [q11EdgeS005G001082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1437317812399 : Int) * 1099511627776 = (1437317812399 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082F02AtanPositive.lo) = q11EdgeS005G001082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1437317812401 : Int) * 1099511627776 = (1437317812401 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082F02AtanPositive.hi) = q11EdgeS005G001082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082F02 : EV := ⟨⟨((865432212435 : Rat) / 274877906944), ((3461728849747 : Rat) / 1099511627776)⟩, ⟨((3141701575997 : Rat) / 2199023255552), ((3141701575999 : Rat) / 2199023255552)⟩, ⟨((1437317812399 : Rat) / 1099511627776), ((1437317812401 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082F02AtU_exact : edge q11EdgeS005G001082F02U q11EdgeS005G001082Y = q11EdgeS005G001082F02 := by
  refine q11Edge082_exact q11EdgeS005G001082F02U q11EdgeS005G001082Y q11EdgeS005G001082F02LogArgument q11EdgeS005G001082F02AtanArgument q11EdgeS005G001082F02LogValue q11EdgeS005G001082F02AtanValue q11EdgeS005G001082F02
    q11EdgeS005G001082F02LogArgument_exact q11EdgeS005G001082F02AtanArgument_exact q11EdgeS005G001082F02LogValue_exact q11EdgeS005G001082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F02U = N3.frac (30670132992853819247741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (30670132992853819247741 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082F02LogValue.lo = N3.frac (3141701575997) (1099511627776) := by simp only [q11EdgeS005G001082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082F02LogValue.hi = N3.frac (3141701575999) (1099511627776) := by simp only [q11EdgeS005G001082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3141701575997 : Int) * (2199023255552 : Int) = (3141701575997 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.lo) = N3.frac (3141701575997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3141701575999 : Int) * (2199023255552 : Int) = (3141701575999 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.hi) = N3.frac (3141701575999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082F02AtanValue.lo = N3.frac (1437317812399) (1099511627776) := by simp only [q11EdgeS005G001082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082F02AtanValue.hi = N3.frac (1437317812401) (1099511627776) := by simp only [q11EdgeS005G001082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3141701575997 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (942678320445 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.lo) - (1 : Rat)) = N3.frac (942678320445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3347878238695803451647320915968000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (30670132992853819247741 : Int) * (942678320445 : Int) * (3347878238695803451647320915968000 : Int) = (5782413891505643903172819848072949 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.lo) - (1 : Rat))) = N3.frac (5782413891505643903172819848072949) (3347878238695803451647320915968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (1437317812399 : Int) * (13077649369905482232997347328 : Int) = (18586431501387532530458046875 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082F02AtanValue.lo) = N3.frac (18586431501387532530458046875) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3347878238695803451647320915968000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3347878238695803451647320915968000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5782413891505643903172819848072949 : Int) * 13077649369905482232997347328 + (18586431501387532530458046875 : Int) * 3347878238695803451647320915968000) * (3347878238695803451647320915968000 : Int) = (10540540355860852230970079848072949 : Int) * 3347878238695803451647320915968000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F02AtanValue.lo)) = N3.frac (10540540355860852230970079848072949) (3347878238695803451647320915968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3141701575999 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (942678320447 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.hi) - (1 : Rat)) = N3.frac (942678320447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (30670132992853819247741 : Int) * (942678320447 : Int) * (16739391193479017258236604579840000 : Int) = (28912069457589559781849806878860227 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.hi) - (1 : Rat))) = N3.frac (28912069457589559781849806878860227) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (1437317812401 : Int) * (13077649369905482232997347328 : Int) = (18586431501413395191229453125 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082F02AtanValue.hi) = N3.frac (18586431501413395191229453125) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((28912069457589559781849806878860227 : Int) * 13077649369905482232997347328 + (18586431501413395191229453125 : Int) * 16739391193479017258236604579840000) * (16739391193479017258236604579840000 : Int) = (52702701779398705626623506878860227 : Int) * 16739391193479017258236604579840000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F02AtanValue.hi)) = N3.frac (52702701779398705626623506878860227) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3347878238695803451647320915968000 : Nat) := by decide +kernel
  have hInt79 : (3461728849740 : Int) * 3347878238695803451647320915968000 ≤ (10540540355860852230970079848072949 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (10540540355860852230970079848072949 : Int) * 1099511627776 < ((3461728849740 : Int)+1) * 3347878238695803451647320915968000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F02AtanValue.lo))) = N3.frac (3461728849740) 1099511627776 := root129_rdn_cert (3461728849740 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (16739391193479017258236604579840000 : Nat) := by decide +kernel
  have hInt83 : ((3461728849747 : Int)-1) * 16739391193479017258236604579840000 < (52702701779398705626623506878860227 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (52702701779398705626623506878860227 : Int) * 1099511627776 ≤ (3461728849747 : Int) * 16739391193479017258236604579840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F02AtanValue.hi))) = N3.frac (3461728849747) 1099511627776 := root129_rup_cert (3461728849747 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082F02.g.lo = N3.frac (865432212435) (274877906944) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3461728849740 : Int) * 274877906944 = (865432212435 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F02AtanValue.lo))) = q11EdgeS005G001082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082F02.g.hi = N3.frac (3461728849747) (1099511627776) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3461728849747 : Int) * 1099511627776 = (3461728849747 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F02AtanValue.hi))) = q11EdgeS005G001082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082F02.l.lo = N3.frac (3141701575997) (2199023255552) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3141701575997 : Int) * 2199023255552 = (3141701575997 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.lo) = q11EdgeS005G001082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082F02.l.hi = N3.frac (3141701575999) (2199023255552) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3141701575999 : Int) * 2199023255552 = (3141701575999 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F02LogValue.hi) = q11EdgeS005G001082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082F02.a.lo = N3.frac (1437317812399) (1099511627776) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1437317812399 : Int) * 1099511627776 = (1437317812399 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082F02AtanValue.lo = q11EdgeS005G001082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082F02.a.hi = N3.frac (1437317812401) (1099511627776) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1437317812401 : Int) * 1099511627776 = (1437317812401 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082F02AtanValue.hi = q11EdgeS005G001082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082F02_exact : edge (q11EdgeS005G001082X + frequencyEdge 2) q11EdgeS005G001082Y = q11EdgeS005G001082F02 := by
  rw [q11EdgeS005G001082F02U_exact]
  exact q11EdgeS005G001082F02AtU_exact

end Li2Lean.P0.Q11Data
end
