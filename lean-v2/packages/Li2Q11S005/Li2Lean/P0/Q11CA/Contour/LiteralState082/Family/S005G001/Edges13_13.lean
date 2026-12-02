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

def q11EdgeS005G001082F04U : Rat := ((45894520594227399337741 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082F04LogArgument : Rat := ((2174800048124870858389006782335113045386983081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082F04AtanArgument : Rat := ((45894520594227399337741 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082F04U_exact : q11EdgeS005G001082X + frequencyEdge 4 = q11EdgeS005G001082F04U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 2 + (9 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (45894520594227399337741 : Int) * 7612193800686790045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X + frequencyEdge 4) = N3.frac (45894520594227399337741) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082F04U = N3.frac (45894520594227399337741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (45894520594227399337741 : Int) * 7612193800686790045000 = (45894520594227399337741 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X + frequencyEdge 4) = q11EdgeS005G001082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082F04LogArgument_exact : q11EdgeS005G001082F04U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082F04LogArgument := by
  have hBridge1 : q11EdgeS005G001082F04U = N3.frac (45894520594227399337741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (45894520594227399337741 : Int) * (45894520594227399337741 : Int) * (57945494459214397845373122565911102025000000 : Int) = (2106307020573962880014084282335113045386983081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F04U * q11EdgeS005G001082F04U) = N3.frac (2106307020573962880014084282335113045386983081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04U ^ 2) = (q11EdgeS005G001082F04U * q11EdgeS005G001082F04U) := pow_two q11EdgeS005G001082F04U
  have hBridge8 : (q11EdgeS005G001082F04U ^ 2) = N3.frac (2106307020573962880014084282335113045386983081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2106307020573962880014084282335113045386983081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (2174800048124870858389006782335113045386983081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082F04U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (2174800048124870858389006782335113045386983081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082F04LogArgument = N3.frac (2174800048124870858389006782335113045386983081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2174800048124870858389006782335113045386983081 : Int) * 57945494459214397845373122565911102025000000 = (2174800048124870858389006782335113045386983081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082F04U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082F04AtanArgument_exact : q11EdgeS005G001082F04U / q11EdgeS005G001082Y = q11EdgeS005G001082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G001082F04U = N3.frac (45894520594227399337741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (45894520594227399337741 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (45894520594227399337741 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F04U / q11EdgeS005G001082Y) = N3.frac (45894520594227399337741) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082F04AtanArgument = N3.frac (45894520594227399337741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (45894520594227399337741 : Int) * 8276051446850000000000 = (45894520594227399337741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082F04U / q11EdgeS005G001082Y) = q11EdgeS005G001082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082F04LogK : Int := 5
def q11EdgeS005G001082F04LogDown : Rat := ((1289583622569 : Rat) / 1099511627776)
def q11EdgeS005G001082F04LogUp : Rat := ((644791811285 : Rat) / 549755813888)
def q11EdgeS005G001082F04LogY : Rat := ((190071994793 : Rat) / 2389095250345)
theorem q11EdgeS005G001082F04LogK_exact : logRed q11EdgeS005G001082F04LogArgument = q11EdgeS005G001082F04LogK := by
  have hBridge1 : q11EdgeS005G001082F04LogArgument = N3.frac (2174800048124870858389006782335113045386983081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (18975015156451226028045077272635994357351321 : Int) * 2174800048124870858389006782335113045386983081 + (-712166912381193617426979467013347947832744728 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082F04LogArgument.num = (2174800048124870858389006782335113045386983081 : Int) ∧ q11EdgeS005G001082F04LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (18975015156451226028045077272635994357351321) (-712166912381193617426979467013347947832744728) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2174800048124870858389006782335113045386983081 := by decide +kernel
  have hInt6 : (2174800048124870858389006782335113045386983081 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2174800048124870858389006782335113045386983081 = 150 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2174800048124870858389006782335113045386983081 : Int) * 1 * (1854255822694860731051939922109155264800000000 : Int) = (2174800048124870858389006782335113045386983081 : Int) * 57945494459214397845373122565911102025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F04LogArgument / pow2z (5 : Int)) = N3.frac (2174800048124870858389006782335113045386983081) (1854255822694860731051939922109155264800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2174800048124870858389006782335113045386983081 : Int) * 3 ≤ (4 : Int) * 1854255822694860731051939922109155264800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1854255822694860731051939922109155264800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1854255822694860731051939922109155264800000000 ≤ (2174800048124870858389006782335113045386983081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 145 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2174800048124870858389006782335113045386983081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G001082F04LogDown_exact : rdn (q11EdgeS005G001082F04LogArgument / pow2z q11EdgeS005G001082F04LogK) = q11EdgeS005G001082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G001082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F04LogArgument = N3.frac (2174800048124870858389006782335113045386983081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1854255822694860731051939922109155264800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2174800048124870858389006782335113045386983081 : Int) * 1 * (1854255822694860731051939922109155264800000000 : Int) = (2174800048124870858389006782335113045386983081 : Int) * 57945494459214397845373122565911102025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F04LogArgument / pow2z q11EdgeS005G001082F04LogK) = N3.frac (2174800048124870858389006782335113045386983081) (1854255822694860731051939922109155264800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1854255822694860731051939922109155264800000000 : Nat) := by decide +kernel
  have hInt17 : (1289583622569 : Int) * 1854255822694860731051939922109155264800000000 ≤ (2174800048124870858389006782335113045386983081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2174800048124870858389006782335113045386983081 : Int) * 1099511627776 < ((1289583622569 : Int)+1) * 1854255822694860731051939922109155264800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082F04LogArgument / pow2z q11EdgeS005G001082F04LogK)) = N3.frac (1289583622569) 1099511627776 := root129_rdn_cert (1289583622569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082F04LogDown = N3.frac (1289583622569) (1099511627776) := by simp only [q11EdgeS005G001082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1289583622569 : Int) * 1099511627776 = (1289583622569 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082F04LogArgument / pow2z q11EdgeS005G001082F04LogK)) = q11EdgeS005G001082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082F04LogUp_exact : rup (q11EdgeS005G001082F04LogArgument / pow2z q11EdgeS005G001082F04LogK) = q11EdgeS005G001082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G001082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F04LogArgument = N3.frac (2174800048124870858389006782335113045386983081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1854255822694860731051939922109155264800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2174800048124870858389006782335113045386983081 : Int) * 1 * (1854255822694860731051939922109155264800000000 : Int) = (2174800048124870858389006782335113045386983081 : Int) * 57945494459214397845373122565911102025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F04LogArgument / pow2z q11EdgeS005G001082F04LogK) = N3.frac (2174800048124870858389006782335113045386983081) (1854255822694860731051939922109155264800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1854255822694860731051939922109155264800000000 : Nat) := by decide +kernel
  have hInt17 : ((1289583622570 : Int)-1) * 1854255822694860731051939922109155264800000000 < (2174800048124870858389006782335113045386983081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2174800048124870858389006782335113045386983081 : Int) * 1099511627776 ≤ (1289583622570 : Int) * 1854255822694860731051939922109155264800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082F04LogArgument / pow2z q11EdgeS005G001082F04LogK)) = N3.frac (1289583622570) 1099511627776 := root129_rup_cert (1289583622570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082F04LogUp = N3.frac (644791811285) (549755813888) := by simp only [q11EdgeS005G001082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1289583622570 : Int) * 549755813888 = (644791811285 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082F04LogArgument / pow2z q11EdgeS005G001082F04LogK)) = q11EdgeS005G001082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082F04LogY_exact : logCoordinate q11EdgeS005G001082F04LogDown = q11EdgeS005G001082F04LogY := by
  have hBridge1 : q11EdgeS005G001082F04LogDown = N3.frac (1289583622569) (1099511627776) := by simp only [q11EdgeS005G001082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1289583622569 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (190071994793 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082F04LogDown - (1 : Rat)) = N3.frac (190071994793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1289583622569 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2389095250345 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082F04LogDown + (1 : Rat)) = N3.frac (2389095250345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (190071994793 : Int) * 1099511627776 * (2389095250345 : Int) = (190071994793 : Int) * 1099511627776 * (2389095250345 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082F04LogDown - (1 : Rat)) / (q11EdgeS005G001082F04LogDown + (1 : Rat))) = N3.frac (190071994793) (2389095250345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082F04LogDown = ((q11EdgeS005G001082F04LogDown - (1 : Rat)) / (q11EdgeS005G001082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082F04LogDown = N3.frac (190071994793) (2389095250345) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (190071994793 : Int) * 2389095250345 = (190071994793 : Int) * 2389095250345 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082F04LogDown = q11EdgeS005G001082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082F04LogH0 : Rat := ((4207137395715800499318015475297650612369757168381836321511322403544232410562624063899725707355442717691507969011291950664727612 : Rat) / 4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125)
def q11EdgeS005G001082F04LogH1 : Rat := ((246112323309469525491461547671049278253412623221776714289561396101813449241214450772421276235521085063 : Rat) / 735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125)
def q11EdgeS005G001082F04LogH2 : Rat := ((25890041275761313770050224882062386372620989324118132195691055651653997228512 : Rat) / 128864716889175104687996137514002324458135884614734535221421469899095548953125)
def q11EdgeS005G001082F04LogH3 : Rat := ((3241252268070723034127604857899462673000278827731663 : Rat) / 22577044769771022253926614686298789065005292321783125)
def q11EdgeS005G001082F04LogH4 : Rat := ((63110683536272732420824916 : Rat) / 565069835406882784039283475)
def q11EdgeS005G001082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082F04LogP1 : Rat := ((36127363204590219112849 : Rat) / 5707776115221038222619025)
def q11EdgeS005G001082F04LogP2 : Rat := ((1305186372116379266136025331017564260596896801 : Rat) / 32578708181487766600182705175034327655130291950625)
def q11EdgeS005G001082F04LogP3 : Rat := ((47152942115129877847764298963656693485025974905359059481088626096049 : Rat) / 185951972423052099116877543310248664441754523253585187909699090763485640625)
def q11EdgeS005G001082F04LogP4 : Rat := ((1703511465958315648301746854168187343511617794501829016879490925108047963568150311044033601 : Rat) / 1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625)
def q11EdgeS005G001082F04LogP5 : Rat := ((61543377453859996376439950913753496783084252967322868206107246862250910703439144462080709089643310522956766839249 : Rat) / 6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625)
def q11EdgeS005G001082F04LogP6 : Rat := ((2223399950112788918500318410649056999680767106067471566393455637428186775289704675315241153221076901511340420741798674766038886573410401 : Rat) / 34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625)
theorem q11EdgeS005G001082F04LogH6_exact : hsum (q11EdgeS005G001082F04LogY ^ 2) 6 0 = q11EdgeS005G001082F04LogH6 := by
  have hBridge1 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge8 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082F04LogH5_exact : hsum (q11EdgeS005G001082F04LogY ^ 2) 5 1 = q11EdgeS005G001082F04LogH5 := by
  have hBridge1 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge8 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36127363204590219112849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5707776115221038222619025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH6)) = q11EdgeS005G001082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 5 0 q11EdgeS005G001082F04LogH6 q11EdgeS005G001082F04LogH5 q11EdgeS005G001082F04LogH6_exact hBridge32
theorem q11EdgeS005G001082F04LogH4_exact : hsum (q11EdgeS005G001082F04LogY ^ 2) 4 2 = q11EdgeS005G001082F04LogH4 := by
  have hBridge1 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge8 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F04LogH4 = N3.frac (63110683536272732420824916) (565069835406882784039283475) := by simp only [q11EdgeS005G001082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62785537267431420448809275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36127363204590219112849 : Int) * (1 : Int) * (62785537267431420448809275 : Int) = (36127363204590219112849 : Int) * 5707776115221038222619025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH5) = N3.frac (36127363204590219112849) (62785537267431420448809275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62785537267431420448809275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (565069835406882784039283475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62785537267431420448809275 + (36127363204590219112849 : Int) * 9) * (565069835406882784039283475 : Int) = (63110683536272732420824916 : Int) * 9 * 62785537267431420448809275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH5)) = N3.frac (63110683536272732420824916) (565069835406882784039283475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (565069835406882784039283475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (565069835406882784039283475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63110683536272732420824916 : Int) * 565069835406882784039283475 = (63110683536272732420824916 : Int) * 565069835406882784039283475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH5)) = q11EdgeS005G001082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 4 1 q11EdgeS005G001082F04LogH5 q11EdgeS005G001082F04LogH4 q11EdgeS005G001082F04LogH5_exact hBridge32
theorem q11EdgeS005G001082F04LogH3_exact : hsum (q11EdgeS005G001082F04LogY ^ 2) 3 3 = q11EdgeS005G001082F04LogH3 := by
  have hBridge1 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge8 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F04LogH3 = N3.frac (3241252268070723034127604857899462673000278827731663) (22577044769771022253926614686298789065005292321783125) := by simp only [q11EdgeS005G001082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F04LogH4 = N3.frac (63110683536272732420824916) (565069835406882784039283475) := by simp only [q11EdgeS005G001082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (565069835406882784039283475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3225292109967288893418087812328398437857898903111875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36127363204590219112849 : Int) * (63110683536272732420824916 : Int) * (3225292109967288893418087812328398437857898903111875 : Int) = (2280022586204877244216720795866319306054274945684 : Int) * 5707776115221038222619025 * 565069835406882784039283475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH4) = N3.frac (2280022586204877244216720795866319306054274945684) (3225292109967288893418087812328398437857898903111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3225292109967288893418087812328398437857898903111875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22577044769771022253926614686298789065005292321783125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3225292109967288893418087812328398437857898903111875 + (2280022586204877244216720795866319306054274945684 : Int) * 7) * (22577044769771022253926614686298789065005292321783125 : Int) = (3241252268070723034127604857899462673000278827731663 : Int) * 7 * 3225292109967288893418087812328398437857898903111875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH4)) = N3.frac (3241252268070723034127604857899462673000278827731663) (22577044769771022253926614686298789065005292321783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22577044769771022253926614686298789065005292321783125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22577044769771022253926614686298789065005292321783125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3241252268070723034127604857899462673000278827731663 : Int) * 22577044769771022253926614686298789065005292321783125 = (3241252268070723034127604857899462673000278827731663 : Int) * 22577044769771022253926614686298789065005292321783125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH4)) = q11EdgeS005G001082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 3 2 q11EdgeS005G001082F04LogH4 q11EdgeS005G001082F04LogH3 q11EdgeS005G001082F04LogH4_exact hBridge32
theorem q11EdgeS005G001082F04LogH2_exact : hsum (q11EdgeS005G001082F04LogY ^ 2) 2 4 = q11EdgeS005G001082F04LogH2 := by
  have hBridge1 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge8 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F04LogH2 = N3.frac (25890041275761313770050224882062386372620989324118132195691055651653997228512) (128864716889175104687996137514002324458135884614734535221421469899095548953125) := by simp only [q11EdgeS005G001082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F04LogH3 = N3.frac (3241252268070723034127604857899462673000278827731663) (22577044769771022253926614686298789065005292321783125) := by simp only [q11EdgeS005G001082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22577044769771022253926614686298789065005292321783125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (128864716889175104687996137514002324458135884614734535221421469899095548953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36127363204590219112849 : Int) * (3241252268070723034127604857899462673000278827731663 : Int) * (128864716889175104687996137514002324458135884614734535221421469899095548953125 : Int) = (117097897926292832450997379261921480993812401171225151406761671834887437887 : Int) * 5707776115221038222619025 * 22577044769771022253926614686298789065005292321783125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH3) = N3.frac (117097897926292832450997379261921480993812401171225151406761671834887437887) (128864716889175104687996137514002324458135884614734535221421469899095548953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128864716889175104687996137514002324458135884614734535221421469899095548953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (128864716889175104687996137514002324458135884614734535221421469899095548953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 128864716889175104687996137514002324458135884614734535221421469899095548953125 + (117097897926292832450997379261921480993812401171225151406761671834887437887 : Int) * 5) * (128864716889175104687996137514002324458135884614734535221421469899095548953125 : Int) = (25890041275761313770050224882062386372620989324118132195691055651653997228512 : Int) * 5 * 128864716889175104687996137514002324458135884614734535221421469899095548953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH3)) = N3.frac (25890041275761313770050224882062386372620989324118132195691055651653997228512) (128864716889175104687996137514002324458135884614734535221421469899095548953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128864716889175104687996137514002324458135884614734535221421469899095548953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (128864716889175104687996137514002324458135884614734535221421469899095548953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25890041275761313770050224882062386372620989324118132195691055651653997228512 : Int) * 128864716889175104687996137514002324458135884614734535221421469899095548953125 = (25890041275761313770050224882062386372620989324118132195691055651653997228512 : Int) * 128864716889175104687996137514002324458135884614734535221421469899095548953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH3)) = q11EdgeS005G001082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 2 3 q11EdgeS005G001082F04LogH3 q11EdgeS005G001082F04LogH2 q11EdgeS005G001082F04LogH3_exact hBridge32
theorem q11EdgeS005G001082F04LogH1_exact : hsum (q11EdgeS005G001082F04LogY ^ 2) 1 5 = q11EdgeS005G001082F04LogH1 := by
  have hBridge1 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge8 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F04LogH1 = N3.frac (246112323309469525491461547671049278253412623221776714289561396101813449241214450772421276235521085063) (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125) := by simp only [q11EdgeS005G001082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F04LogH2 = N3.frac (25890041275761313770050224882062386372620989324118132195691055651653997228512) (128864716889175104687996137514002324458135884614734535221421469899095548953125) := by simp only [q11EdgeS005G001082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (128864716889175104687996137514002324458135884614734535221421469899095548953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36127363204590219112849 : Int) * (25890041275761313770050224882062386372620989324118132195691055651653997228512 : Int) * (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 : Int) = (935338924551261301376214846416579668386722370084542466297614475405296540540065918296165057368350688 : Int) * 5707776115221038222619025 * 128864716889175104687996137514002324458135884614734535221421469899095548953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH2) = N3.frac (935338924551261301376214846416579668386722370084542466297614475405296540540065918296165057368350688) (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 + (935338924551261301376214846416579668386722370084542466297614475405296540540065918296165057368350688 : Int) * 3) * (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 : Int) = (246112323309469525491461547671049278253412623221776714289561396101813449241214450772421276235521085063 : Int) * 3 * 735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH2)) = N3.frac (246112323309469525491461547671049278253412623221776714289561396101813449241214450772421276235521085063) (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (246112323309469525491461547671049278253412623221776714289561396101813449241214450772421276235521085063 : Int) * 735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 = (246112323309469525491461547671049278253412623221776714289561396101813449241214450772421276235521085063 : Int) * 735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH2)) = q11EdgeS005G001082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 1 4 q11EdgeS005G001082F04LogH2 q11EdgeS005G001082F04LogH1 q11EdgeS005G001082F04LogH2_exact hBridge32
theorem q11EdgeS005G001082F04LogH0_exact : hsum (q11EdgeS005G001082F04LogY ^ 2) 0 6 = q11EdgeS005G001082F04LogH0 := by
  have hBridge1 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge8 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082F04LogH0 = N3.frac (4207137395715800499318015475297650612369757168381836321511322403544232410562624063899725707355442717691507969011291950664727612) (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125) := by simp only [q11EdgeS005G001082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082F04LogH1 = N3.frac (246112323309469525491461547671049278253412623221776714289561396101813449241214450772421276235521085063) (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125) := by simp only [q11EdgeS005G001082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36127363204590219112849 : Int) * (246112323309469525491461547671049278253412623221776714289561396101813449241214450772421276235521085063 : Int) * (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 : Int) = (8891389293326741037124489300528329016633899818703222946013416331313075312297902889999888078400141354726601843059117725274487 : Int) * 5707776115221038222619025 * 735530953154754792570255998473898095755077702555076515469791344879224458102023154562375333534458203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH1) = N3.frac (8891389293326741037124489300528329016633899818703222946013416331313075312297902889999888078400141354726601843059117725274487) (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 + (8891389293326741037124489300528329016633899818703222946013416331313075312297902889999888078400141354726601843059117725274487 : Int) * 1) * (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 : Int) = (4207137395715800499318015475297650612369757168381836321511322403544232410562624063899725707355442717691507969011291950664727612 : Int) * 1 * 4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH1)) = N3.frac (4207137395715800499318015475297650612369757168381836321511322403544232410562624063899725707355442717691507969011291950664727612) (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4207137395715800499318015475297650612369757168381836321511322403544232410562624063899725707355442717691507969011291950664727612 : Int) * 4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 = (4207137395715800499318015475297650612369757168381836321511322403544232410562624063899725707355442717691507969011291950664727612 : Int) * 4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082F04LogY ^ 2) * q11EdgeS005G001082F04LogH1)) = q11EdgeS005G001082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 0 5 q11EdgeS005G001082F04LogH1 q11EdgeS005G001082F04LogH0 q11EdgeS005G001082F04LogH1_exact hBridge32
theorem q11EdgeS005G001082F04LogP0_exact : (q11EdgeS005G001082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082F04LogP0 := by
  have hBridge1 : q11EdgeS005G001082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082F04LogP1_exact : (q11EdgeS005G001082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082F04LogP1 := by
  have hBridge1 : q11EdgeS005G001082F04LogP1 = N3.frac (36127363204590219112849) (5707776115221038222619025) := by simp only [q11EdgeS005G001082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge10 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (36127363204590219112849 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 1 * 5707776115221038222619025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F04LogP0 * (q11EdgeS005G001082F04LogY ^ 2)) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36127363204590219112849 : Int) * 5707776115221038222619025 = (36127363204590219112849 : Int) * 5707776115221038222619025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F04LogP0 * (q11EdgeS005G001082F04LogY ^ 2)) = q11EdgeS005G001082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 0 q11EdgeS005G001082F04LogP0 q11EdgeS005G001082F04LogP1 q11EdgeS005G001082F04LogP0_exact hBridge19
theorem q11EdgeS005G001082F04LogP2_exact : (q11EdgeS005G001082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082F04LogP2 := by
  have hBridge1 : q11EdgeS005G001082F04LogP2 = N3.frac (1305186372116379266136025331017564260596896801) (32578708181487766600182705175034327655130291950625) := by simp only [q11EdgeS005G001082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F04LogP1 = N3.frac (36127363204590219112849) (5707776115221038222619025) := by simp only [q11EdgeS005G001082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge10 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge9.trans hBridge8
  have hInt11 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32578708181487766600182705175034327655130291950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36127363204590219112849 : Int) * (36127363204590219112849 : Int) * (32578708181487766600182705175034327655130291950625 : Int) = (1305186372116379266136025331017564260596896801 : Int) * 5707776115221038222619025 * 5707776115221038222619025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F04LogP1 * (q11EdgeS005G001082F04LogY ^ 2)) = N3.frac (1305186372116379266136025331017564260596896801) (32578708181487766600182705175034327655130291950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32578708181487766600182705175034327655130291950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32578708181487766600182705175034327655130291950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1305186372116379266136025331017564260596896801 : Int) * 32578708181487766600182705175034327655130291950625 = (1305186372116379266136025331017564260596896801 : Int) * 32578708181487766600182705175034327655130291950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F04LogP1 * (q11EdgeS005G001082F04LogY ^ 2)) = q11EdgeS005G001082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 1 q11EdgeS005G001082F04LogP1 q11EdgeS005G001082F04LogP2 q11EdgeS005G001082F04LogP1_exact hBridge19
theorem q11EdgeS005G001082F04LogP3_exact : (q11EdgeS005G001082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082F04LogP3 := by
  have hBridge1 : q11EdgeS005G001082F04LogP3 = N3.frac (47152942115129877847764298963656693485025974905359059481088626096049) (185951972423052099116877543310248664441754523253585187909699090763485640625) := by simp only [q11EdgeS005G001082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F04LogP2 = N3.frac (1305186372116379266136025331017564260596896801) (32578708181487766600182705175034327655130291950625) := by simp only [q11EdgeS005G001082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge10 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge9.trans hBridge8
  have hInt11 : (32578708181487766600182705175034327655130291950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (185951972423052099116877543310248664441754523253585187909699090763485640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1305186372116379266136025331017564260596896801 : Int) * (36127363204590219112849 : Int) * (185951972423052099116877543310248664441754523253585187909699090763485640625 : Int) = (47152942115129877847764298963656693485025974905359059481088626096049 : Int) * 32578708181487766600182705175034327655130291950625 * 5707776115221038222619025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F04LogP2 * (q11EdgeS005G001082F04LogY ^ 2)) = N3.frac (47152942115129877847764298963656693485025974905359059481088626096049) (185951972423052099116877543310248664441754523253585187909699090763485640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185951972423052099116877543310248664441754523253585187909699090763485640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (185951972423052099116877543310248664441754523253585187909699090763485640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (47152942115129877847764298963656693485025974905359059481088626096049 : Int) * 185951972423052099116877543310248664441754523253585187909699090763485640625 = (47152942115129877847764298963656693485025974905359059481088626096049 : Int) * 185951972423052099116877543310248664441754523253585187909699090763485640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F04LogP2 * (q11EdgeS005G001082F04LogY ^ 2)) = q11EdgeS005G001082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 2 q11EdgeS005G001082F04LogP2 q11EdgeS005G001082F04LogP3 q11EdgeS005G001082F04LogP2_exact hBridge19
theorem q11EdgeS005G001082F04LogP4_exact : (q11EdgeS005G001082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082F04LogP4 := by
  have hBridge1 : q11EdgeS005G001082F04LogP4 = N3.frac (1703511465958315648301746854168187343511617794501829016879490925108047963568150311044033601) (1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625) := by simp only [q11EdgeS005G001082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F04LogP3 = N3.frac (47152942115129877847764298963656693485025974905359059481088626096049) (185951972423052099116877543310248664441754523253585187909699090763485640625) := by simp only [q11EdgeS005G001082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge10 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge9.trans hBridge8
  have hInt11 : (185951972423052099116877543310248664441754523253585187909699090763485640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (47152942115129877847764298963656693485025974905359059481088626096049 : Int) * (36127363204590219112849 : Int) * (1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625 : Int) = (1703511465958315648301746854168187343511617794501829016879490925108047963568150311044033601 : Int) * 185951972423052099116877543310248664441754523253585187909699090763485640625 * 5707776115221038222619025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F04LogP3 * (q11EdgeS005G001082F04LogY ^ 2)) = N3.frac (1703511465958315648301746854168187343511617794501829016879490925108047963568150311044033601) (1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1703511465958315648301746854168187343511617794501829016879490925108047963568150311044033601 : Int) * 1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625 = (1703511465958315648301746854168187343511617794501829016879490925108047963568150311044033601 : Int) * 1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F04LogP3 * (q11EdgeS005G001082F04LogY ^ 2)) = q11EdgeS005G001082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 3 q11EdgeS005G001082F04LogP3 q11EdgeS005G001082F04LogP4 q11EdgeS005G001082F04LogP3_exact hBridge19
theorem q11EdgeS005G001082F04LogP5_exact : (q11EdgeS005G001082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082F04LogP5 := by
  have hBridge1 : q11EdgeS005G001082F04LogP5 = N3.frac (61543377453859996376439950913753496783084252967322868206107246862250910703439144462080709089643310522956766839249) (6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625) := by simp only [q11EdgeS005G001082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F04LogP4 = N3.frac (1703511465958315648301746854168187343511617794501829016879490925108047963568150311044033601) (1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625) := by simp only [q11EdgeS005G001082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge10 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge9.trans hBridge8
  have hInt11 : (1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1703511465958315648301746854168187343511617794501829016879490925108047963568150311044033601 : Int) * (36127363204590219112849 : Int) * (6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625 : Int) = (61543377453859996376439950913753496783084252967322868206107246862250910703439144462080709089643310522956766839249 : Int) * 1061372226774537940216819622617457569632146756933732345555254465915186808228027640061147667437890625 * 5707776115221038222619025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F04LogP4 * (q11EdgeS005G001082F04LogY ^ 2)) = N3.frac (61543377453859996376439950913753496783084252967322868206107246862250910703439144462080709089643310522956766839249) (6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61543377453859996376439950913753496783084252967322868206107246862250910703439144462080709089643310522956766839249 : Int) * 6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625 = (61543377453859996376439950913753496783084252967322868206107246862250910703439144462080709089643310522956766839249 : Int) * 6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F04LogP4 * (q11EdgeS005G001082F04LogY ^ 2)) = q11EdgeS005G001082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 4 q11EdgeS005G001082F04LogP4 q11EdgeS005G001082F04LogP5 q11EdgeS005G001082F04LogP4_exact hBridge19
theorem q11EdgeS005G001082F04LogP6_exact : (q11EdgeS005G001082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082F04LogP6 := by
  have hBridge1 : q11EdgeS005G001082F04LogP6 = N3.frac (2223399950112788918500318410649056999680767106067471566393455637428186775289704675315241153221076901511340420741798674766038886573410401) (34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625) := by simp only [q11EdgeS005G001082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082F04LogP5 = N3.frac (61543377453859996376439950913753496783084252967322868206107246862250910703439144462080709089643310522956766839249) (6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625) := by simp only [q11EdgeS005G001082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge10 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge9.trans hBridge8
  have hInt11 : (6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61543377453859996376439950913753496783084252967322868206107246862250910703439144462080709089643310522956766839249 : Int) * (36127363204590219112849 : Int) * (34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625 : Int) = (2223399950112788918500318410649056999680767106067471566393455637428186775289704675315241153221076901511340420741798674766038886573410401 : Int) * 6058075045342674975874301567095414550293107169643770705000445868994111594877815528152562509779282216936192449016208994140625 * 5707776115221038222619025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082F04LogP5 * (q11EdgeS005G001082F04LogY ^ 2)) = N3.frac (2223399950112788918500318410649056999680767106067471566393455637428186775289704675315241153221076901511340420741798674766038886573410401) (34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2223399950112788918500318410649056999680767106067471566393455637428186775289704675315241153221076901511340420741798674766038886573410401 : Int) * 34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625 = (2223399950112788918500318410649056999680767106067471566393455637428186775289704675315241153221076901511340420741798674766038886573410401 : Int) * 34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082F04LogP5 * (q11EdgeS005G001082F04LogY ^ 2)) = q11EdgeS005G001082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04LogY ^ 2) 5 q11EdgeS005G001082F04LogP5 q11EdgeS005G001082F04LogP6 q11EdgeS005G001082F04LogP5_exact hBridge19
def q11EdgeS005G001082F04LogPositive : QI := ⟨((498242208329 : Rat) / 137438953472), ((1992968833317 : Rat) / 549755813888)⟩
theorem q11EdgeS005G001082F04LogPositive_exact : logPos q11EdgeS005G001082F04LogArgument q11EdgeS005G001082F04LogK = q11EdgeS005G001082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082F04LogArgument q11EdgeS005G001082F04LogK q11EdgeS005G001082F04LogDown q11EdgeS005G001082F04LogUp q11EdgeS005G001082F04LogY q11EdgeS005G001082F04LogH0 q11EdgeS005G001082F04LogP6 q11EdgeS005G001082F04LogPositive
    q11EdgeS005G001082F04LogDown_exact q11EdgeS005G001082F04LogUp_exact q11EdgeS005G001082F04LogY_exact q11EdgeS005G001082F04LogH0_exact q11EdgeS005G001082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F04LogDown = N3.frac (1289583622569) (1099511627776) := by simp only [q11EdgeS005G001082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082F04LogUp = N3.frac (644791811285) (549755813888) := by simp only [q11EdgeS005G001082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082F04LogY = N3.frac (190071994793) (2389095250345) := by simp only [q11EdgeS005G001082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082F04LogH0 = N3.frac (4207137395715800499318015475297650612369757168381836321511322403544232410562624063899725707355442717691507969011291950664727612) (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125) := by simp only [q11EdgeS005G001082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082F04LogP6 = N3.frac (2223399950112788918500318410649056999680767106067471566393455637428186775289704675315241153221076901511340420741798674766038886573410401) (34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625) := by simp only [q11EdgeS005G001082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1289583622569 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2389095250345 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2389095250345 ≤ (190071994793 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G001082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (190071994793 : Int) * (4207137395715800499318015475297650612369757168381836321511322403544232410562624063899725707355442717691507969011291950664727612 : Int) * (10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125 : Int) = (799658997171929213014200637471868467319477745899346817538078345777003587485640919273965163922591950037270071666232289004948919556827324316 : Int) * 2389095250345 * 4198246006422473758280890985997122283353123268563133098565308987212919335250326161009725819277042576336781367168232832939453125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0) = N3.frac (799658997171929213014200637471868467319477745899346817538078345777003587485640919273965163922591950037270071666232289004948919556827324316) (10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (799658997171929213014200637471868467319477745899346817538078345777003587485640919273965163922591950037270071666232289004948919556827324316 : Int) * (10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125 : Int) = (1599317994343858426028401274943736934638955491798693635076156691554007174971281838547930327845183900074540143332464578009897839113654648632 : Int) * 1 * 10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0)) = N3.frac (1599317994343858426028401274943736934638955491798693635076156691554007174971281838547930327845183900074540143332464578009897839113654648632) (10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (82610460598116240424951021611382851287070028370023893510077834771678212814667979446982877147710500922575019517471782633619471493499053269073004906148326416015625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (190071994793 : Int) * (2223399950112788918500318410649056999680767106067471566393455637428186775289704675315241153221076901511340420741798674766038886573410401 : Int) * (82610460598116240424951021611382851287070028370023893510077834771678212814667979446982877147710500922575019517471782633619471493499053269073004906148326416015625 : Int) = (422606063740594475079900622317729597793682968046702134274212453706526812664296208113026272108575844001916070281685586907584843742016779351124041993 : Int) * 2389095250345 * 34578136048023528358018753889308674987009637016148924468166958111092729461640756174420762950968714078892757900821987385323329342169385940566650390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) = N3.frac (422606063740594475079900622317729597793682968046702134274212453706526812664296208113026272108575844001916070281685586907584843742016779351124041993) (82610460598116240424951021611382851287070028370023893510077834771678212814667979446982877147710500922575019517471782633619471493499053269073004906148326416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2389095250345 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (190071994793 : Int) * (190071994793 : Int) * (5707776115221038222619025 : Int) = (36127363204590219112849 : Int) * 2389095250345 * 2389095250345 := by decide +kernel
  have hBridge36 : (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) = N3.frac (36127363204590219112849) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G001082F04LogY ^ 2) = (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogY) := pow_two q11EdgeS005G001082F04LogY
  have hBridge38 : (q11EdgeS005G001082F04LogY ^ 2) = N3.frac (36127363204590219112849) (5707776115221038222619025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5707776115221038222619025 - (36127363204590219112849 : Int) * 1) * (5707776115221038222619025 : Int) = (5671648752016448003506176 : Int) * 1 * 5707776115221038222619025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2)) = N3.frac (5671648752016448003506176) (5707776115221038222619025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82610460598116240424951021611382851287070028370023893510077834771678212814667979446982877147710500922575019517471782633619471493499053269073004906148326416015625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5707776115221038222619025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (82087577770500101932112610936320549332636422092271772347746599396917373277002220227396868126439177141471797805371177403456125137745699395468780162252800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5671648752016448003506176 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (422606063740594475079900622317729597793682968046702134274212453706526812664296208113026272108575844001916070281685586907584843742016779351124041993 : Int) * 5707776115221038222619025 * (82087577770500101932112610936320549332636422092271772347746599396917373277002220227396868126439177141471797805371177403456125137745699395468780162252800000000000 : Int) = (422606063740594475079900622317729597793682968046702134274212453706526812664296208113026272108575844001916070281685586907584843742016779351124041993 : Int) * 82610460598116240424951021611382851287070028370023893510077834771678212814667979446982877147710500922575019517471782633619471493499053269073004906148326416015625 * (5671648752016448003506176 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2))) = N3.frac (422606063740594475079900622317729597793682968046702134274212453706526812664296208113026272108575844001916070281685586907584843742016779351124041993) (82087577770500101932112610936320549332636422092271772347746599396917373277002220227396868126439177141471797805371177403456125137745699395468780162252800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (82087577770500101932112610936320549332636422092271772347746599396917373277002220227396868126439177141471797805371177403456125137745699395468780162252800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (41043788885250050966056305468160274666318211046135886173873299698458686638501110113698434063219588570735898902685588701728062568872849697734390081126400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (422606063740594475079900622317729597793682968046702134274212453706526812664296208113026272108575844001916070281685586907584843742016779351124041993 : Int) * (41043788885250050966056305468160274666318211046135886173873299698458686638501110113698434063219588570735898902685588701728062568872849697734390081126400000000000 : Int) = (422606063740594475079900622317729597793682968046702134274212453706526812664296208113026272108575844001916070281685586907584843742016779351124041993 : Int) * 1 * 82087577770500101932112610936320549332636422092271772347746599396917373277002220227396868126439177141471797805371177403456125137745699395468780162252800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2)))) = N3.frac (422606063740594475079900622317729597793682968046702134274212453706526812664296208113026272108575844001916070281685586907584843742016779351124041993) (41043788885250050966056305468160274666318211046135886173873299698458686638501110113698434063219588570735898902685588701728062568872849697734390081126400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS005G001082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G001082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G001082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G001082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((644791811285 : Int) * 1099511627776 - (1289583622569 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G001082F04LogUp - q11EdgeS005G001082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1289583622569 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1289583622569 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1289583622569 : Int) = (1 : Int) * 1099511627776 * (1289583622569 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G001082F04LogUp - q11EdgeS005G001082F04LogDown) / q11EdgeS005G001082F04LogDown) = N3.frac (1) (1289583622569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (41043788885250050966056305468160274666318211046135886173873299698458686638501110113698434063219588570735898902685588701728062568872849697734390081126400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (861919566590251070287182414831365767992682431968853609651339293667632419408523312387667115327611359985453876956397362736289313946329843652422191703654400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1599317994343858426028401274943736934638955491798693635076156691554007174971281838547930327845183900074540143332464578009897839113654648632 : Int) * 41043788885250050966056305468160274666318211046135886173873299698458686638501110113698434063219588570735898902685588701728062568872849697734390081126400000000000 - (422606063740594475079900622317729597793682968046702134274212453706526812664296208113026272108575844001916070281685586907584843742016779351124041993 : Int) * 10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125) * (861919566590251070287182414831365767992682431968853609651339293667632419408523312387667115327611359985453876956397362736289313946329843652422191703654400000000000 : Int) = (137435907677230417527617880229928500275873266153017246613486274526865738727023304597852607969002861988486993556621647448271462812135702809173148933646601203026499 : Int) * 10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125 * 41043788885250050966056305468160274666318211046135886173873299698458686638501110113698434063219588570735898902685588701728062568872849697734390081126400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2))))) = N3.frac (137435907677230417527617880229928500275873266153017246613486274526865738727023304597852607969002861988486993556621647448271462812135702809173148933646601203026499) (861919566590251070287182414831365767992682431968853609651339293667632419408523312387667115327611359985453876956397362736289313946329843652422191703654400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G001082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (861919566590251070287182414831365767992682431968853609651339293667632419408523312387667115327611359985453876956397362736289313946329843652422191703654400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((137435907677230417527617880229928500275873266153017246613486274526865738727023304597852607969002861988486993556621647448271462812135702809173148933646601203026499 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 861919566590251070287182414831365767992682431968853609651339293667632419408523312387667115327611359985453876956397362736289313946329843652422191703654400000000000) * (1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000 : Int) = (6102776357294225066152446564839929980563545863483599375448863832981259129064184831141278824646866939985300398772434454895336735189791491322854392295249422170091339625327 : Int) * 861919566590251070287182414831365767992682431968853609651339293667632419408523312387667115327611359985453876956397362736289313946329843652422191703654400000000000 * 200000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2))))) + ((q11EdgeS005G001082F04LogK : Rat) * L2.lo)) = N3.frac (6102776357294225066152446564839929980563545863483599375448863832981259129064184831141278824646866939985300398772434454895336735189791491322854392295249422170091339625327) (1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (41043788885250050966056305468160274666318211046135886173873299698458686638501110113698434063219588570735898902685588701728062568872849697734390081126400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1599317994343858426028401274943736934638955491798693635076156691554007174971281838547930327845183900074540143332464578009897839113654648632 : Int) * 41043788885250050966056305468160274666318211046135886173873299698458686638501110113698434063219588570735898902685588701728062568872849697734390081126400000000000 + (422606063740594475079900622317729597793682968046702134274212453706526812664296208113026272108575844001916070281685586907584843742016779351124041993 : Int) * 10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125) * (172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000 : Int) = (27487181535449633396458997039576371220402122159224916259628847203301051130015795744796901681948721818383110748413945584644658721357164274522062727675869682558041 : Int) * 10030009593723796421374278267020448750997108061345483138554442435137727923068168962880433684185496260824546453426320583742731325899267578125 * 41043788885250050966056305468160274666318211046135886173873299698458686638501110113698434063219588570735898902685588701728062568872849697734390081126400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2))))) = N3.frac (27487181535449633396458997039576371220402122159224916259628847203301051130015795744796901681948721818383110748413945584644658721357164274522062727675869682558041) (172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1289583622569 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((27487181535449633396458997039576371220402122159224916259628847203301051130015795744796901681948721818383110748413945584644658721357164274522062727675869682558041 : Int) * 1289583622569 + (1 : Int) * 172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000) * (172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000 : Int) = (27487181535583307483428744286080755175508895904481726155236102280032895449354636623917421562634642634889287908443879627443976315508841668977186733031389682558041 : Int) * 172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000 * 1289583622569 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2))))) + ((q11EdgeS005G001082F04LogUp - q11EdgeS005G001082F04LogDown) / q11EdgeS005G001082F04LogDown)) = N3.frac (27487181535583307483428744286080755175508895904481726155236102280032895449354636623917421562634642634889287908443879627443976315508841668977186733031389682558041) (172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G001082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((27487181535583307483428744286080755175508895904481726155236102280032895449354636623917421562634642634889287908443879627443976315508841668977186733031389682558041 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000) * (1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000 : Int) = (6102776357295565144070093906702091173831333217865529478969679553749116563767322672918764492500798517617913253386176266397047063608132296692765000305487696443579263372433 : Int) * 172383913318050214057436482966273153598536486393770721930267858733526483881704662477533423065522271997090775391279472547257862789265968730484438340730880000000000 * 100000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2))))) + ((q11EdgeS005G001082F04LogUp - q11EdgeS005G001082F04LogDown) / q11EdgeS005G001082F04LogDown)) + ((q11EdgeS005G001082F04LogK : Rat) * L2.hi)) = N3.frac (6102776357295565144070093906702091173831333217865529478969679553749116563767322672918764492500798517617913253386176266397047063608132296692765000305487696443579263372433) (1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3985937666632 : Int) * 1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000 ≤ (6102776357294225066152446564839929980563545863483599375448863832981259129064184831141278824646866939985300398772434454895336735189791491322854392295249422170091339625327 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (6102776357294225066152446564839929980563545863483599375448863832981259129064184831141278824646866939985300398772434454895336735189791491322854392295249422170091339625327 : Int) * 1099511627776 < ((3985937666632 : Int)+1) * 1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2))))) + ((q11EdgeS005G001082F04LogK : Rat) * L2.lo))) = N3.frac (3985937666632) 1099511627776 := root129_rdn_cert (3985937666632 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3985937666634 : Int)-1) * 1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000 < (6102776357295565144070093906702091173831333217865529478969679553749116563767322672918764492500798517617913253386176266397047063608132296692765000305487696443579263372433 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (6102776357295565144070093906702091173831333217865529478969679553749116563767322672918764492500798517617913253386176266397047063608132296692765000305487696443579263372433 : Int) * 1099511627776 ≤ (3985937666634 : Int) * 1683436653496584121654653153967511265610707874939167206350272057944594569157272094507162334624240937471589603430463599094315066301425475883637093171200000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2))))) + ((q11EdgeS005G001082F04LogUp - q11EdgeS005G001082F04LogDown) / q11EdgeS005G001082F04LogDown)) + ((q11EdgeS005G001082F04LogK : Rat) * L2.hi))) = N3.frac (3985937666634) 1099511627776 := root129_rup_cert (3985937666634 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G001082F04LogPositive.lo = N3.frac (498242208329) (137438953472) := by simp only [q11EdgeS005G001082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G001082F04LogPositive.hi = N3.frac (1992968833317) (549755813888) := by simp only [q11EdgeS005G001082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3985937666632 : Int) * 137438953472 = (498242208329 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2))))) + ((q11EdgeS005G001082F04LogK : Rat) * L2.lo))) = q11EdgeS005G001082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3985937666634 : Int) * 549755813888 = (1992968833317 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082F04LogY * q11EdgeS005G001082F04LogP6) / ((1 : Rat) - (q11EdgeS005G001082F04LogY ^ 2))))) + ((q11EdgeS005G001082F04LogUp - q11EdgeS005G001082F04LogDown) / q11EdgeS005G001082F04LogDown)) + ((q11EdgeS005G001082F04LogK : Rat) * L2.hi))) = q11EdgeS005G001082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G001082F04LogValue : QI := ⟨((498242208329 : Rat) / 137438953472), ((1992968833317 : Rat) / 549755813888)⟩
theorem q11EdgeS005G001082F04LogValue_exact : logI q11EdgeS005G001082F04LogArgument = q11EdgeS005G001082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082F04LogArgument q11EdgeS005G001082F04LogK q11EdgeS005G001082F04LogPositive q11EdgeS005G001082F04LogValue q11EdgeS005G001082F04LogK_exact q11EdgeS005G001082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F04LogArgument = N3.frac (2174800048124870858389006782335113045386983081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (2174800048124870858389006782335113045386983081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082F04LogPositive.lo = N3.frac (498242208329) (137438953472) := by simp only [q11EdgeS005G001082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082F04LogPositive.hi = N3.frac (1992968833317) (549755813888) := by simp only [q11EdgeS005G001082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082F04LogValue.lo = N3.frac (498242208329) (137438953472) := by simp only [q11EdgeS005G001082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082F04LogValue.hi = N3.frac (1992968833317) (549755813888) := by simp only [q11EdgeS005G001082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (498242208329 : Int) * 137438953472 = (498242208329 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082F04LogPositive.lo = q11EdgeS005G001082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1992968833317 : Int) * 549755813888 = (1992968833317 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082F04LogPositive.hi = q11EdgeS005G001082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082F04AtanMagnitude : Rat := ((45894520594227399337741 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082F04AtanReduced : Rat := ((8276051446850000000000 : Rat) / 45894520594227399337741)
def q11EdgeS005G001082F04AtanRatio : Rat := ((-12790314806827399337741 : Rat) / 191854133823759597350964)
def q11EdgeS005G001082F04AtanDown : Rat := ((-36650499973 : Rat) / 549755813888)
def q11EdgeS005G001082F04AtanUp : Rat := ((-73300999945 : Rat) / 1099511627776)
def q11EdgeS005G001082F04AtanIndex : Nat := 1
theorem q11EdgeS005G001082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082F04AtanArgument = q11EdgeS005G001082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082F04AtanArgument = N3.frac (45894520594227399337741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (45894520594227399337741 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082F04AtanMagnitude = N3.frac (45894520594227399337741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (45894520594227399337741 : Int) * 8276051446850000000000 = (45894520594227399337741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082F04AtanArgument = q11EdgeS005G001082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082F04AtanMagnitude = q11EdgeS005G001082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G001082F04AtanMagnitude = N3.frac (45894520594227399337741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8276051446850000000000 < (45894520594227399337741 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (45894520594227399337741 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (45894520594227399337741 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8276051446850000000000 * (45894520594227399337741 : Int) = (8276051446850000000000 : Int) * 1 * (45894520594227399337741 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G001082F04AtanMagnitude) = N3.frac (8276051446850000000000) (45894520594227399337741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G001082F04AtanReduced = N3.frac (8276051446850000000000) (45894520594227399337741) := by simp only [q11EdgeS005G001082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (45894520594227399337741 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (45894520594227399337741 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8276051446850000000000 : Int) * 45894520594227399337741 = (8276051446850000000000 : Int) * 45894520594227399337741 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G001082F04AtanMagnitude) = q11EdgeS005G001082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G001082F04AtanIndex_exact : atIdx q11EdgeS005G001082F04AtanReduced = q11EdgeS005G001082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G001082F04AtanReduced = N3.frac (8276051446850000000000) (45894520594227399337741) := by simp only [q11EdgeS005G001082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (45894520594227399337741 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 45894520594227399337741 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (45894520594227399337741 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8276051446850000000000 : Int) * 8 < (3 : Int) * 45894520594227399337741 := by decide +kernel
  have hBridge25 : q11EdgeS005G001082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G001082F04AtanIndex]
theorem q11EdgeS005G001082F04AtanRatio_exact : (q11EdgeS005G001082F04AtanReduced - (q11EdgeS005G001082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082F04AtanReduced * ((q11EdgeS005G001082F04AtanIndex : Rat) / 4)) = q11EdgeS005G001082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G001082F04AtanReduced = N3.frac (8276051446850000000000) (45894520594227399337741) := by simp only [q11EdgeS005G001082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G001082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G001082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (45894520594227399337741 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (183578082376909597350964 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8276051446850000000000 : Int) * 4 - (1 : Int) * 45894520594227399337741) * (183578082376909597350964 : Int) = (-12790314806827399337741 : Int) * 45894520594227399337741 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082F04AtanReduced - ((q11EdgeS005G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-12790314806827399337741) (183578082376909597350964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (45894520594227399337741 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (45894520594227399337741 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8276051446850000000000 : Int) * (1 : Int) * (45894520594227399337741 : Int) = (2069012861712500000000 : Int) * 45894520594227399337741 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082F04AtanReduced * ((q11EdgeS005G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2069012861712500000000) (45894520594227399337741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45894520594227399337741 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45894520594227399337741 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 45894520594227399337741 + (2069012861712500000000 : Int) * 1) * (45894520594227399337741 : Int) = (47963533455939899337741 : Int) * 1 * 45894520594227399337741 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082F04AtanReduced * ((q11EdgeS005G001082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (47963533455939899337741) (45894520594227399337741) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (183578082376909597350964 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (45894520594227399337741 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (191854133823759597350964 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47963533455939899337741 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-12790314806827399337741 : Int) * 45894520594227399337741 * (191854133823759597350964 : Int) = (-12790314806827399337741 : Int) * 183578082376909597350964 * (47963533455939899337741 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082F04AtanReduced - ((q11EdgeS005G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082F04AtanReduced * ((q11EdgeS005G001082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12790314806827399337741) (191854133823759597350964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082F04AtanRatio = N3.frac (-12790314806827399337741) (191854133823759597350964) := by simp only [q11EdgeS005G001082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (191854133823759597350964 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (191854133823759597350964 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-12790314806827399337741 : Int) * 191854133823759597350964 = (-12790314806827399337741 : Int) * 191854133823759597350964 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082F04AtanReduced - ((q11EdgeS005G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082F04AtanReduced * ((q11EdgeS005G001082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082F04AtanDown_exact : rdn q11EdgeS005G001082F04AtanRatio = q11EdgeS005G001082F04AtanDown := by
  have hBridge1 : q11EdgeS005G001082F04AtanRatio = N3.frac (-12790314806827399337741) (191854133823759597350964) := by simp only [q11EdgeS005G001082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (191854133823759597350964 : Nat) := by decide +kernel
  have hInt3 : (-73300999946 : Int) * 191854133823759597350964 ≤ (-12790314806827399337741 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-12790314806827399337741 : Int) * 1099511627776 < ((-73300999946 : Int)+1) * 191854133823759597350964 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082F04AtanRatio) = N3.frac (-73300999946) 1099511627776 := root129_rdn_cert (-73300999946 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-73300999946 : Int) * 549755813888 = (-36650499973 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082F04AtanRatio) = q11EdgeS005G001082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082F04AtanUp_exact : rup q11EdgeS005G001082F04AtanRatio = q11EdgeS005G001082F04AtanUp := by
  have hBridge1 : q11EdgeS005G001082F04AtanRatio = N3.frac (-12790314806827399337741) (191854133823759597350964) := by simp only [q11EdgeS005G001082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (191854133823759597350964 : Nat) := by decide +kernel
  have hInt3 : ((-73300999945 : Int)-1) * 191854133823759597350964 < (-12790314806827399337741 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-12790314806827399337741 : Int) * 1099511627776 ≤ (-73300999945 : Int) * 191854133823759597350964 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082F04AtanRatio) = N3.frac (-73300999945) 1099511627776 := root129_rup_cert (-73300999945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082F04AtanUp = N3.frac (-73300999945) (1099511627776) := by simp only [q11EdgeS005G001082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-73300999945 : Int) * 1099511627776 = (-73300999945 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082F04AtanRatio) = q11EdgeS005G001082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082F04AtanH0 : Rat := ((8724878353163736104996893605062049755233813950243919406044898583544334802983064103873560259079010753388499189658988608157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G001082F04AtanH1 : Rat := ((9611355310941197821612806501123626245599508415299955108361097427177688758811400406029001067270107 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G001082F04AtanH2 : Rat := ((19071114321515764752002310705632056148621905738771079370965277057581632237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G001082F04AtanH3 : Rat := ((9011894966893264233648500956529812584299488646095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G001082F04AtanH4 : Rat := ((3312456671605792373435423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G001082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082F04AtanP1 : Rat := ((1343259148270873000729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G001082F04AtanP2 : Rat := ((1804345139413391176424252020307932834531441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G001082F04AtanP3 : Rat := ((2423703115155121433698049570100041142064078830364786054366420489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G001082F04AtanP4 : Rat := ((3255661382124730040544073333852522845621528071957892262172633826104207822750017536481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G001082F04AtanP5 : Rat := ((4373196935211238071924886550721482370977373209536770379855348857357509660704298717840259981131980697094649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G001082F04AtanP6 : Rat := ((5874336790412639829138520084144299544022908654470102316945490942231685476192975407001180071604818973906516824708384786758999121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G001082F04AtanH6_exact : hsum (-q11EdgeS005G001082F04AtanDown ^ 2) 6 0 = q11EdgeS005G001082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge8 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (-1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082F04AtanH5_exact : hsum (-q11EdgeS005G001082F04AtanDown ^ 2) 5 1 = q11EdgeS005G001082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge8 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (-1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1343259148270873000729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH6)) = q11EdgeS005G001082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F04AtanDown ^ 2) 5 0 q11EdgeS005G001082F04AtanH6 q11EdgeS005G001082F04AtanH5 q11EdgeS005G001082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8d68012be968b2a0 : q11EdgeS005G001082F04AtanH4 = N3.frac (3312456671605792373435423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanH4_exact : hsum (-q11EdgeS005G001082F04AtanDown ^ 2) 4 2 = q11EdgeS005G001082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge8 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (-1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F04AtanH4 = N3.frac (3312456671605792373435423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d68012be968b2a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1343259148270873000729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1343259148270873000729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH5) = N3.frac (-1343259148270873000729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1343259148270873000729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312456671605792373435423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH5)) = N3.frac (3312456671605792373435423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312456671605792373435423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312456671605792373435423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH5)) = q11EdgeS005G001082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F04AtanDown ^ 2) 4 1 q11EdgeS005G001082F04AtanH5 q11EdgeS005G001082F04AtanH4 q11EdgeS005G001082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33c350ccf45390e9 : q11EdgeS005G001082F04AtanH3 = N3.frac (9011894966893264233648500956529812584299488646095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanH3_exact : hsum (-q11EdgeS005G001082F04AtanDown ^ 2) 3 3 = q11EdgeS005G001082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge8 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (-1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F04AtanH3 = N3.frac (9011894966893264233648500956529812584299488646095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33c350ccf45390e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F04AtanH4 = N3.frac (3312456671605792373435423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d68012be968b2a0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1343259148270873000729 : Int) * (3312456671605792373435423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4449487727385367533828420843169799974513423367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH4) = N3.frac (-4449487727385367533828420843169799974513423367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4449487727385367533828420843169799974513423367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9011894966893264233648500956529812584299488646095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH4)) = N3.frac (9011894966893264233648500956529812584299488646095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9011894966893264233648500956529812584299488646095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9011894966893264233648500956529812584299488646095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH4)) = q11EdgeS005G001082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F04AtanDown ^ 2) 3 2 q11EdgeS005G001082F04AtanH4 q11EdgeS005G001082F04AtanH3 q11EdgeS005G001082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba9c9e80c4ac766a : q11EdgeS005G001082F04AtanH2 = N3.frac (19071114321515764752002310705632056148621905738771079370965277057581632237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanH2_exact : hsum (-q11EdgeS005G001082F04AtanDown ^ 2) 2 4 = q11EdgeS005G001082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge8 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (-1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F04AtanH2 = N3.frac (19071114321515764752002310705632056148621905738771079370965277057581632237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba9c9e80c4ac766a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F04AtanH3 = N3.frac (9011894966893264233648500956529812584299488646095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33c350ccf45390e9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1343259148270873000729 : Int) * (9011894966893264233648500956529812584299488646095 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12105310357535613353366508919971681114513666417046431989048018158003255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH3) = N3.frac (-12105310357535613353366508919971681114513666417046431989048018158003255) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12105310357535613353366508919971681114513666417046431989048018158003255 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19071114321515764752002310705632056148621905738771079370965277057581632237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH3)) = N3.frac (19071114321515764752002310705632056148621905738771079370965277057581632237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19071114321515764752002310705632056148621905738771079370965277057581632237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19071114321515764752002310705632056148621905738771079370965277057581632237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH3)) = q11EdgeS005G001082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F04AtanDown ^ 2) 2 3 q11EdgeS005G001082F04AtanH3 q11EdgeS005G001082F04AtanH2 q11EdgeS005G001082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e15a8a51f268315 : q11EdgeS005G001082F04AtanH1 = N3.frac (9611355310941197821612806501123626245599508415299955108361097427177688758811400406029001067270107) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanH1_exact : hsum (-q11EdgeS005G001082F04AtanDown ^ 2) 1 5 = q11EdgeS005G001082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge8 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (-1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F04AtanH1 = N3.frac (9611355310941197821612806501123626245599508415299955108361097427177688758811400406029001067270107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6e15a8a51f268315
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F04AtanH2 = N3.frac (19071114321515764752002310705632056148621905738771079370965277057581632237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba9c9e80c4ac766a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1343259148270873000729 : Int) * (19071114321515764752002310705632056148621905738771079370965277057581632237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-25617448780095714192857837258532708955662378926349381048406701863966644612973950519909910900773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH2) = N3.frac (-25617448780095714192857837258532708955662378926349381048406701863966644612973950519909910900773) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-25617448780095714192857837258532708955662378926349381048406701863966644612973950519909910900773 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9611355310941197821612806501123626245599508415299955108361097427177688758811400406029001067270107 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH2)) = N3.frac (9611355310941197821612806501123626245599508415299955108361097427177688758811400406029001067270107) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9611355310941197821612806501123626245599508415299955108361097427177688758811400406029001067270107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9611355310941197821612806501123626245599508415299955108361097427177688758811400406029001067270107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH2)) = q11EdgeS005G001082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F04AtanDown ^ 2) 1 4 q11EdgeS005G001082F04AtanH2 q11EdgeS005G001082F04AtanH1 q11EdgeS005G001082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f70c7650dbe3f6c5 : q11EdgeS005G001082F04AtanH0 = N3.frac (8724878353163736104996893605062049755233813950243919406044898583544334802983064103873560259079010753388499189658988608157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanH0_exact : hsum (-q11EdgeS005G001082F04AtanDown ^ 2) 0 6 = q11EdgeS005G001082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge8 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (-1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082F04AtanH0 = N3.frac (8724878353163736104996893605062049755233813950243919406044898583544334802983064103873560259079010753388499189658988608157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f70c7650dbe3f6c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082F04AtanH1 = N3.frac (9611355310941197821612806501123626245599508415299955108361097427177688758811400406029001067270107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6e15a8a51f268315
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1343259148270873000729 : Int) * (9611355310941197821612806501123626245599508415299955108361097427177688758811400406029001067270107 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12910540948703605118106327545798042180669030374498047039314961781196457064157321313667425604268139116778633471450908003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH1) = N3.frac (-12910540948703605118106327545798042180669030374498047039314961781196457064157321313667425604268139116778633471450908003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12910540948703605118106327545798042180669030374498047039314961781196457064157321313667425604268139116778633471450908003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8724878353163736104996893605062049755233813950243919406044898583544334802983064103873560259079010753388499189658988608157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH1)) = N3.frac (8724878353163736104996893605062049755233813950243919406044898583544334802983064103873560259079010753388499189658988608157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8724878353163736104996893605062049755233813950243919406044898583544334802983064103873560259079010753388499189658988608157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8724878353163736104996893605062049755233813950243919406044898583544334802983064103873560259079010753388499189658988608157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082F04AtanDown ^ 2)) * q11EdgeS005G001082F04AtanH1)) = q11EdgeS005G001082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082F04AtanDown ^ 2) 0 5 q11EdgeS005G001082F04AtanH1 q11EdgeS005G001082F04AtanH0 q11EdgeS005G001082F04AtanH1_exact hBridge33
theorem q11EdgeS005G001082F04AtanP0_exact : (q11EdgeS005G001082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G001082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce2a7767e4837f46 : q11EdgeS005G001082F04AtanP1 = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanP1_exact : (q11EdgeS005G001082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G001082F04AtanP1 = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce2a7767e4837f46
  have hBridge2 : q11EdgeS005G001082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge10 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1343259148270873000729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F04AtanP0 * (q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1343259148270873000729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1343259148270873000729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F04AtanP0 * (q11EdgeS005G001082F04AtanDown ^ 2)) = q11EdgeS005G001082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04AtanDown ^ 2) 0 q11EdgeS005G001082F04AtanP0 q11EdgeS005G001082F04AtanP1 q11EdgeS005G001082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_676977ab43358a75 : q11EdgeS005G001082F04AtanP2 = N3.frac (1804345139413391176424252020307932834531441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanP2_exact : (q11EdgeS005G001082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G001082F04AtanP2 = N3.frac (1804345139413391176424252020307932834531441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_676977ab43358a75
  have hBridge2 : q11EdgeS005G001082F04AtanP1 = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce2a7767e4837f46
  have hBridge3 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge10 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1343259148270873000729 : Int) * (1343259148270873000729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1804345139413391176424252020307932834531441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F04AtanP1 * (q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (1804345139413391176424252020307932834531441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1804345139413391176424252020307932834531441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1804345139413391176424252020307932834531441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F04AtanP1 * (q11EdgeS005G001082F04AtanDown ^ 2)) = q11EdgeS005G001082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04AtanDown ^ 2) 1 q11EdgeS005G001082F04AtanP1 q11EdgeS005G001082F04AtanP2 q11EdgeS005G001082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ff3ef2e30eea56b6 : q11EdgeS005G001082F04AtanP3 = N3.frac (2423703115155121433698049570100041142064078830364786054366420489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanP3_exact : (q11EdgeS005G001082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G001082F04AtanP3 = N3.frac (2423703115155121433698049570100041142064078830364786054366420489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ff3ef2e30eea56b6
  have hBridge2 : q11EdgeS005G001082F04AtanP2 = N3.frac (1804345139413391176424252020307932834531441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_676977ab43358a75
  have hBridge3 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge10 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1804345139413391176424252020307932834531441 : Int) * (1343259148270873000729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2423703115155121433698049570100041142064078830364786054366420489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F04AtanP2 * (q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (2423703115155121433698049570100041142064078830364786054366420489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2423703115155121433698049570100041142064078830364786054366420489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2423703115155121433698049570100041142064078830364786054366420489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F04AtanP2 * (q11EdgeS005G001082F04AtanDown ^ 2)) = q11EdgeS005G001082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04AtanDown ^ 2) 2 q11EdgeS005G001082F04AtanP2 q11EdgeS005G001082F04AtanP3 q11EdgeS005G001082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_48c3d11300ee7b37 : q11EdgeS005G001082F04AtanP4 = N3.frac (3255661382124730040544073333852522845621528071957892262172633826104207822750017536481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanP4_exact : (q11EdgeS005G001082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G001082F04AtanP4 = N3.frac (3255661382124730040544073333852522845621528071957892262172633826104207822750017536481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_48c3d11300ee7b37
  have hBridge2 : q11EdgeS005G001082F04AtanP3 = N3.frac (2423703115155121433698049570100041142064078830364786054366420489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ff3ef2e30eea56b6
  have hBridge3 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge10 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2423703115155121433698049570100041142064078830364786054366420489 : Int) * (1343259148270873000729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3255661382124730040544073333852522845621528071957892262172633826104207822750017536481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F04AtanP3 * (q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (3255661382124730040544073333852522845621528071957892262172633826104207822750017536481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3255661382124730040544073333852522845621528071957892262172633826104207822750017536481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3255661382124730040544073333852522845621528071957892262172633826104207822750017536481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F04AtanP3 * (q11EdgeS005G001082F04AtanDown ^ 2)) = q11EdgeS005G001082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04AtanDown ^ 2) 3 q11EdgeS005G001082F04AtanP3 q11EdgeS005G001082F04AtanP4 q11EdgeS005G001082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b8f73d3535897566 : q11EdgeS005G001082F04AtanP5 = N3.frac (4373196935211238071924886550721482370977373209536770379855348857357509660704298717840259981131980697094649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanP5_exact : (q11EdgeS005G001082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G001082F04AtanP5 = N3.frac (4373196935211238071924886550721482370977373209536770379855348857357509660704298717840259981131980697094649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b8f73d3535897566
  have hBridge2 : q11EdgeS005G001082F04AtanP4 = N3.frac (3255661382124730040544073333852522845621528071957892262172633826104207822750017536481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_48c3d11300ee7b37
  have hBridge3 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge10 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3255661382124730040544073333852522845621528071957892262172633826104207822750017536481 : Int) * (1343259148270873000729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4373196935211238071924886550721482370977373209536770379855348857357509660704298717840259981131980697094649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F04AtanP4 * (q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (4373196935211238071924886550721482370977373209536770379855348857357509660704298717840259981131980697094649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4373196935211238071924886550721482370977373209536770379855348857357509660704298717840259981131980697094649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4373196935211238071924886550721482370977373209536770379855348857357509660704298717840259981131980697094649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F04AtanP4 * (q11EdgeS005G001082F04AtanDown ^ 2)) = q11EdgeS005G001082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04AtanDown ^ 2) 4 q11EdgeS005G001082F04AtanP4 q11EdgeS005G001082F04AtanP5 q11EdgeS005G001082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3346ffd2589bbb0 : q11EdgeS005G001082F04AtanP6 = N3.frac (5874336790412639829138520084144299544022908654470102316945490942231685476192975407001180071604818973906516824708384786758999121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanP6_exact : (q11EdgeS005G001082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G001082F04AtanP6 = N3.frac (5874336790412639829138520084144299544022908654470102316945490942231685476192975407001180071604818973906516824708384786758999121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3346ffd2589bbb0
  have hBridge2 : q11EdgeS005G001082F04AtanP5 = N3.frac (4373196935211238071924886550721482370977373209536770379855348857357509660704298717840259981131980697094649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b8f73d3535897566
  have hBridge3 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36650499973 : Int) * (-36650499973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1343259148270873000729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082F04AtanDown ^ 2) = (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanDown) := pow_two q11EdgeS005G001082F04AtanDown
  have hBridge10 : (q11EdgeS005G001082F04AtanDown ^ 2) = N3.frac (1343259148270873000729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4373196935211238071924886550721482370977373209536770379855348857357509660704298717840259981131980697094649 : Int) * (1343259148270873000729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5874336790412639829138520084144299544022908654470102316945490942231685476192975407001180071604818973906516824708384786758999121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082F04AtanP5 * (q11EdgeS005G001082F04AtanDown ^ 2)) = N3.frac (5874336790412639829138520084144299544022908654470102316945490942231685476192975407001180071604818973906516824708384786758999121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5874336790412639829138520084144299544022908654470102316945490942231685476192975407001180071604818973906516824708384786758999121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5874336790412639829138520084144299544022908654470102316945490942231685476192975407001180071604818973906516824708384786758999121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082F04AtanP5 * (q11EdgeS005G001082F04AtanDown ^ 2)) = q11EdgeS005G001082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082F04AtanDown ^ 2) 5 q11EdgeS005G001082F04AtanP5 q11EdgeS005G001082F04AtanP6 q11EdgeS005G001082F04AtanP5_exact hBridge19
def q11EdgeS005G001082F04AtanSeries : QI := ⟨((-1256383713824420470660273955337485535064084268134425229792761749020481296546742206759675420628535025808308486782771954146610121876133549233588617894764472637 : Rat) / (45045 * 2 ^ 507)), ((-1256383713807253553423721894120742879131527489969227726662648392426476525880655870717746242747646546695198262264335596030482254121102091262979208517468821187 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G001082F04AtanShifted : QI := ⟨((321125203855855893856736611560578800321476366693250341020536039894013709462724150516360305872407573813759547719310631143979650357193871366541987928813177016765993806814547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((321125203857493058666373607875534432896459131454026755825555667339310120323482807983149275549074302008591181406663228230160953435919886407955640192025348550131464596005549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G001082F04AtanPositive : QI := ⟨((2506190833552235570480717289080690964677934522590397872822855261209593340880704405470049692676009603202184798329402823333587730091879441644669331973332920998633784394734931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2506190833553872735299353911856381564936922666373000410907391407268415743772851909352603454031085057307948860075155100153586275033796737411095813296671399143943053006512813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G001082F04AtanValue : QI := ⟨((765472315695 : Rat) / 549755813888), ((47842019731 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_1f8e3112eeed22a8 : q11EdgeS005G001082F04AtanSeries.lo = N3.frac (-1256383713824420470660273955337485535064084268134425229792761749020481296546742206759675420628535025808308486782771954146610121876133549233588617894764472637) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f16326ffd9bd7d6 : q11EdgeS005G001082F04AtanSeries.hi = N3.frac (-1256383713807253553423721894120742879131527489969227726662648392426476525880655870717746242747646546695198262264335596030482254121102091262979208517468821187) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanSeries_exact : atser q11EdgeS005G001082F04AtanRatio = q11EdgeS005G001082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082F04AtanRatio q11EdgeS005G001082F04AtanDown q11EdgeS005G001082F04AtanUp q11EdgeS005G001082F04AtanH0 q11EdgeS005G001082F04AtanP6 q11EdgeS005G001082F04AtanSeries
    q11EdgeS005G001082F04AtanDown_exact q11EdgeS005G001082F04AtanUp_exact q11EdgeS005G001082F04AtanH0_exact q11EdgeS005G001082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F04AtanDown = N3.frac (-36650499973) (549755813888) := by simp only [q11EdgeS005G001082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082F04AtanUp = N3.frac (-73300999945) (1099511627776) := by simp only [q11EdgeS005G001082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082F04AtanH0 = N3.frac (8724878353163736104996893605062049755233813950243919406044898583544334802983064103873560259079010753388499189658988608157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f70c7650dbe3f6c5
  have hBridge7 : q11EdgeS005G001082F04AtanP6 = N3.frac (5874336790412639829138520084144299544022908654470102316945490942231685476192975407001180071604818973906516824708384786758999121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3346ffd2589bbb0
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-36650499973 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-36650499973 : Int) * (8724878353163736104996893605062049755233813950243919406044898583544334802983064103873560259079010753388499189658988608157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-319771153847055794580767774237410527217521554792101791534662731572979380941033751258475189470789156621931899209107283862465436079761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanH0) = N3.frac (-319771153847055794580767774237410527217521554792101791534662731572979380941033751258475189470789156621931899209107283862465436079761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G001082F04AtanDown) = N3.frac (36650499973) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-36650499973) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (36650499973 : Int) * (5874336790412639829138520084144299544022908654470102316945490942231685476192975407001180071604818973906516824708384786758999121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (215297380378411362716700054957190608166315525952037951296517953220734133104955137297086414225320555869830682588498702359984308041717523733 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G001082F04AtanDown) * q11EdgeS005G001082F04AtanP6) = N3.frac (215297380378411362716700054957190608166315525952037951296517953220734133104955137297086414225320555869830682588498702359984308041717523733) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (215297380378411362716700054957190608166315525952037951296517953220734133104955137297086414225320555869830682588498702359984308041717523733 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (215297380378411362716700054957190608166315525952037951296517953220734133104955137297086414225320555869830682588498702359984308041717523733 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G001082F04AtanDown) * q11EdgeS005G001082F04AtanP6) / (13 : Rat)) = N3.frac (215297380378411362716700054957190608166315525952037951296517953220734133104955137297086414225320555869830682588498702359984308041717523733) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-319771153847055794580767774237410527217521554792101791534662731572979380941033751258475189470789156621931899209107283862465436079761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (215297380378411362716700054957190608166315525952037951296517953220734133104955137297086414225320555869830682588498702359984308041717523733 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1256383713824420470660273955337485535064084268134425229792761749020481296546742206759675420628535025808308486782771954146610121876133549233588617894764472637 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanH0) - (((-q11EdgeS005G001082F04AtanDown) * q11EdgeS005G001082F04AtanP6) / (13 : Rat))) = N3.frac (-1256383713824420470660273955337485535064084268134425229792761749020481296546742206759675420628535025808308486782771954146610121876133549233588617894764472637) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-319771153847055794580767774237410527217521554792101791534662731572979380941033751258475189470789156621931899209107283862465436079761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (215297380378411362716700054957190608166315525952037951296517953220734133104955137297086414225320555869830682588498702359984308041717523733 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1256383713824418978649427932946741908332703414803510637226166901397478811677326387072133003289433556999457905311319776219979783580126194542333888792325002947 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanH0) + (((-q11EdgeS005G001082F04AtanDown) * q11EdgeS005G001082F04AtanP6) / (13 : Rat))) = N3.frac (-1256383713824418978649427932946741908332703414803510637226166901397478811677326387072133003289433556999457905311319776219979783580126194542333888792325002947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-73300999945 : Int) * 549755813888 - (-36650499973 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G001082F04AtanUp - q11EdgeS005G001082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1256383713824418978649427932946741908332703414803510637226166901397478811677326387072133003289433556999457905311319776219979783580126194542333888792325002947 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1256383713807253553423721894120742879131527489969227726662648392426476525880655870717746242747646546695198262264335596030482254121102091262979208517468821187 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanH0) + (((-q11EdgeS005G001082F04AtanDown) * q11EdgeS005G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G001082F04AtanUp - q11EdgeS005G001082F04AtanDown)) = N3.frac (-1256383713807253553423721894120742879131527489969227726662648392426476525880655870717746242747646546695198262264335596030482254121102091262979208517468821187) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G001082F04AtanSeries.lo = N3.frac (-1256383713824420470660273955337485535064084268134425229792761749020481296546742206759675420628535025808308486782771954146610121876133549233588617894764472637) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f8e3112eeed22a8
  have hBridge53 : q11EdgeS005G001082F04AtanSeries.hi = N3.frac (-1256383713807253553423721894120742879131527489969227726662648392426476525880655870717746242747646546695198262264335596030482254121102091262979208517468821187) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f16326ffd9bd7d6
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1256383713824420470660273955337485535064084268134425229792761749020481296546742206759675420628535025808308486782771954146610121876133549233588617894764472637 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1256383713824420470660273955337485535064084268134425229792761749020481296546742206759675420628535025808308486782771954146610121876133549233588617894764472637 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanH0) - (((-q11EdgeS005G001082F04AtanDown) * q11EdgeS005G001082F04AtanP6) / (13 : Rat))) = q11EdgeS005G001082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1256383713807253553423721894120742879131527489969227726662648392426476525880655870717746242747646546695198262264335596030482254121102091262979208517468821187 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1256383713807253553423721894120742879131527489969227726662648392426476525880655870717746242747646546695198262264335596030482254121102091262979208517468821187 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G001082F04AtanDown * q11EdgeS005G001082F04AtanH0) + (((-q11EdgeS005G001082F04AtanDown) * q11EdgeS005G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G001082F04AtanUp - q11EdgeS005G001082F04AtanDown)) = q11EdgeS005G001082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_aec9fcfe448eb58a : q11EdgeS005G001082F04AtanShifted.lo = N3.frac (321125203855855893856736611560578800321476366693250341020536039894013709462724150516360305872407573813759547719310631143979650357193871366541987928813177016765993806814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5fdcfc354359f5b : q11EdgeS005G001082F04AtanShifted.hi = N3.frac (321125203857493058666373607875534432896459131454026755825555667339310120323482807983149275549074302008591181406663228230160953435919886407955640192025348550131464596005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanShifted_exact : atanS q11EdgeS005G001082F04AtanReduced = q11EdgeS005G001082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082F04AtanReduced q11EdgeS005G001082F04AtanRatio q11EdgeS005G001082F04AtanIndex q11EdgeS005G001082F04AtanSeries q11EdgeS005G001082F04AtanShifted
    q11EdgeS005G001082F04AtanIndex_exact q11EdgeS005G001082F04AtanRatio_exact q11EdgeS005G001082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082F04AtanSeries.lo = N3.frac (-1256383713824420470660273955337485535064084268134425229792761749020481296546742206759675420628535025808308486782771954146610121876133549233588617894764472637) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f8e3112eeed22a8
  have hBridge9 : q11EdgeS005G001082F04AtanSeries.hi = N3.frac (-1256383713807253553423721894120742879131527489969227726662648392426476525880655870717746242747646546695198262264335596030482254121102091262979208517468821187) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f16326ffd9bd7d6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1256383713824420470660273955337485535064084268134425229792761749020481296546742206759675420628535025808308486782771954146610121876133549233588617894764472637 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (321125203855855893856736611560578800321476366693250341020536039894013709462724150516360305872407573813759547719310631143979650357193871366541987928813177016765993806814547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G001082F04AtanSeries.lo) = N3.frac (321125203855855893856736611560578800321476366693250341020536039894013709462724150516360305872407573813759547719310631143979650357193871366541987928813177016765993806814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1256383713807253553423721894120742879131527489969227726662648392426476525880655870717746242747646546695198262264335596030482254121102091262979208517468821187 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (321125203857493058666373607875534432896459131454026755825555667339310120323482807983149275549074302008591181406663228230160953435919886407955640192025348550131464596005549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G001082F04AtanSeries.hi) = N3.frac (321125203857493058666373607875534432896459131454026755825555667339310120323482807983149275549074302008591181406663228230160953435919886407955640192025348550131464596005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082F04AtanShifted.lo = N3.frac (321125203855855893856736611560578800321476366693250341020536039894013709462724150516360305872407573813759547719310631143979650357193871366541987928813177016765993806814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aec9fcfe448eb58a
  have hBridge21 : q11EdgeS005G001082F04AtanShifted.hi = N3.frac (321125203857493058666373607875534432896459131454026755825555667339310120323482807983149275549074302008591181406663228230160953435919886407955640192025348550131464596005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5fdcfc354359f5b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (321125203855855893856736611560578800321476366693250341020536039894013709462724150516360305872407573813759547719310631143979650357193871366541987928813177016765993806814547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (321125203855855893856736611560578800321476366693250341020536039894013709462724150516360305872407573813759547719310631143979650357193871366541987928813177016765993806814547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G001082F04AtanSeries.lo) = q11EdgeS005G001082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (321125203857493058666373607875534432896459131454026755825555667339310120323482807983149275549074302008591181406663228230160953435919886407955640192025348550131464596005549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (321125203857493058666373607875534432896459131454026755825555667339310120323482807983149275549074302008591181406663228230160953435919886407955640192025348550131464596005549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G001082F04AtanSeries.hi) = q11EdgeS005G001082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aa31ee12f484f262 : q11EdgeS005G001082F04AtanPositive.lo = N3.frac (2506190833552235570480717289080690964677934522590397872822855261209593340880704405470049692676009603202184798329402823333587730091879441644669331973332920998633784394734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d7054a6f92d0521 : q11EdgeS005G001082F04AtanPositive.hi = N3.frac (2506190833553872735299353911856381564936922666373000410907391407268415743772851909352603454031085057307948860075155100153586275033796737411095813296671399143943053006512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082F04AtanPositive_exact : atanP q11EdgeS005G001082F04AtanMagnitude = q11EdgeS005G001082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082F04AtanMagnitude q11EdgeS005G001082F04AtanReduced q11EdgeS005G001082F04AtanShifted q11EdgeS005G001082F04AtanPositive
    q11EdgeS005G001082F04AtanReduced_exact q11EdgeS005G001082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F04AtanMagnitude = N3.frac (45894520594227399337741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8276051446850000000000 < (45894520594227399337741 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G001082F04AtanShifted.lo = N3.frac (321125203855855893856736611560578800321476366693250341020536039894013709462724150516360305872407573813759547719310631143979650357193871366541987928813177016765993806814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aec9fcfe448eb58a
  have hBridge24 : q11EdgeS005G001082F04AtanShifted.hi = N3.frac (321125203857493058666373607875534432896459131454026755825555667339310120323482807983149275549074302008591181406663228230160953435919886407955640192025348550131464596005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5fdcfc354359f5b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (321125203857493058666373607875534432896459131454026755825555667339310120323482807983149275549074302008591181406663228230160953435919886407955640192025348550131464596005549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2506190833552235570480717289080690964677934522590397872822855261209593340880704405470049692676009603202184798329402823333587730091879441644669331973332920998633784394734931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082F04AtanShifted.hi) = N3.frac (2506190833552235570480717289080690964677934522590397872822855261209593340880704405470049692676009603202184798329402823333587730091879441644669331973332920998633784394734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (321125203855855893856736611560578800321476366693250341020536039894013709462724150516360305872407573813759547719310631143979650357193871366541987928813177016765993806814547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2506190833553872735299353911856381564936922666373000410907391407268415743772851909352603454031085057307948860075155100153586275033796737411095813296671399143943053006512813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082F04AtanShifted.lo) = N3.frac (2506190833553872735299353911856381564936922666373000410907391407268415743772851909352603454031085057307948860075155100153586275033796737411095813296671399143943053006512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G001082F04AtanPositive.lo = N3.frac (2506190833552235570480717289080690964677934522590397872822855261209593340880704405470049692676009603202184798329402823333587730091879441644669331973332920998633784394734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa31ee12f484f262
  have hBridge46 : q11EdgeS005G001082F04AtanPositive.hi = N3.frac (2506190833553872735299353911856381564936922666373000410907391407268415743772851909352603454031085057307948860075155100153586275033796737411095813296671399143943053006512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d7054a6f92d0521
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2506190833552235570480717289080690964677934522590397872822855261209593340880704405470049692676009603202184798329402823333587730091879441644669331973332920998633784394734931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2506190833552235570480717289080690964677934522590397872822855261209593340880704405470049692676009603202184798329402823333587730091879441644669331973332920998633784394734931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082F04AtanShifted.hi) = q11EdgeS005G001082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2506190833553872735299353911856381564936922666373000410907391407268415743772851909352603454031085057307948860075155100153586275033796737411095813296671399143943053006512813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2506190833553872735299353911856381564936922666373000410907391407268415743772851909352603454031085057307948860075155100153586275033796737411095813296671399143943053006512813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082F04AtanShifted.lo) = q11EdgeS005G001082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G001082F04AtanValue_exact : atanI q11EdgeS005G001082F04AtanArgument = q11EdgeS005G001082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082F04AtanArgument q11EdgeS005G001082F04AtanMagnitude q11EdgeS005G001082F04AtanPositive q11EdgeS005G001082F04AtanValue
    q11EdgeS005G001082F04AtanMagnitude_exact q11EdgeS005G001082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F04AtanArgument = N3.frac (45894520594227399337741) (8276051446850000000000) := by simp only [q11EdgeS005G001082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (45894520594227399337741 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082F04AtanPositive.lo = N3.frac (2506190833552235570480717289080690964677934522590397872822855261209593340880704405470049692676009603202184798329402823333587730091879441644669331973332920998633784394734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa31ee12f484f262
  have hBridge10 : q11EdgeS005G001082F04AtanPositive.hi = N3.frac (2506190833553872735299353911856381564936922666373000410907391407268415743772851909352603454031085057307948860075155100153586275033796737411095813296671399143943053006512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d7054a6f92d0521
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1530944631390 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2506190833552235570480717289080690964677934522590397872822855261209593340880704405470049692676009603202184798329402823333587730091879441644669331973332920998633784394734931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 791726528426044267809859417428601282789061519210463200535308730436083993471046996929647524463937276753568002167692072193578348996914011874678621144003751962030907857043456 rfl
  have hInt13 : (2506190833552235570480717289080690964677934522590397872822855261209593340880704405470049692676009603202184798329402823333587730091879441644669331973332920998633784394734931 : Int) * 1099511627776 < ((1530944631390 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1008198763720949268991216386936623373114242203494735205742460552716874342210698185256838087215998670009880370470564072808987463028347310514080943373372248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G001082F04AtanPositive.lo) = N3.frac (1530944631390) 1099511627776 := root129_rdn_cert (1530944631390 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1530944631392 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2506190833553872735299353911856381564936922666373000410907391407268415743772851909352603454031085057307948860075155100153586275033796737411095813296671399143943053006512813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 791882990955803660155630826365957771979808315462635841303046696923917819991267890093617975915027324263577769544189026229989779483266659941871740790223142237953751030693887 rfl
  have hInt17 : (2506190833553872735299353911856381564936922666373000410907391407268415743772851909352603454031085057307948860075155100153586275033796737411095813296671399143943053006512813 : Int) * 1099511627776 ≤ (1530944631392 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1008042301191189876645444977999266883923495407242562564974722586229040515690477292092867635764908622499870603094067118772576032541994662446887823727152857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G001082F04AtanPositive.hi) = N3.frac (1530944631392) 1099511627776 := root129_rup_cert (1530944631392 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082F04AtanValue.lo = N3.frac (765472315695) (549755813888) := by simp only [q11EdgeS005G001082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082F04AtanValue.hi = N3.frac (47842019731) (34359738368) := by simp only [q11EdgeS005G001082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1530944631390 : Int) * 549755813888 = (765472315695 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082F04AtanPositive.lo) = q11EdgeS005G001082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1530944631392 : Int) * 34359738368 = (47842019731 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082F04AtanPositive.hi) = q11EdgeS005G001082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082F04 : EV := ⟨⟨((7051182360403 : Rat) / 1099511627776), ((7051182360413 : Rat) / 1099511627776)⟩, ⟨((498242208329 : Rat) / 274877906944), ((1992968833317 : Rat) / 1099511627776)⟩, ⟨((765472315695 : Rat) / 549755813888), ((47842019731 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS005G001082F04AtU_exact : edge q11EdgeS005G001082F04U q11EdgeS005G001082Y = q11EdgeS005G001082F04 := by
  refine q11Edge082_exact q11EdgeS005G001082F04U q11EdgeS005G001082Y q11EdgeS005G001082F04LogArgument q11EdgeS005G001082F04AtanArgument q11EdgeS005G001082F04LogValue q11EdgeS005G001082F04AtanValue q11EdgeS005G001082F04
    q11EdgeS005G001082F04LogArgument_exact q11EdgeS005G001082F04AtanArgument_exact q11EdgeS005G001082F04LogValue_exact q11EdgeS005G001082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082F04U = N3.frac (45894520594227399337741) (7612193800686790045000) := by simp only [q11EdgeS005G001082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (45894520594227399337741 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082F04LogValue.lo = N3.frac (498242208329) (137438953472) := by simp only [q11EdgeS005G001082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082F04LogValue.hi = N3.frac (1992968833317) (549755813888) := by simp only [q11EdgeS005G001082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (498242208329 : Int) * (274877906944 : Int) = (498242208329 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.lo) = N3.frac (498242208329) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1992968833317 : Int) * (1099511627776 : Int) = (1992968833317 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.hi) = N3.frac (1992968833317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082F04AtanValue.lo = N3.frac (765472315695) (549755813888) := by simp only [q11EdgeS005G001082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082F04AtanValue.hi = N3.frac (47842019731) (34359738368) := by simp only [q11EdgeS005G001082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((498242208329 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (223364301385 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.lo) - (1 : Rat)) = N3.frac (223364301385) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (418484779836975431455915114496000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (45894520594227399337741 : Int) * (223364301385 : Int) * (418484779836975431455915114496000 : Int) = (2050239505985819623379986025814257 : Int) * 7612193800686790045000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.lo) - (1 : Rat))) = N3.frac (2050239505985819623379986025814257) (418484779836975431455915114496000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (765472315695 : Int) * (6538824684952741116498673664 : Int) = (9898575415361288614548046875 : Int) * 1522438760137358009 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082F04AtanValue.lo) = N3.frac (9898575415361288614548046875) (6538824684952741116498673664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (418484779836975431455915114496000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (418484779836975431455915114496000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2050239505985819623379986025814257 : Int) * 6538824684952741116498673664 + (9898575415361288614548046875 : Int) * 418484779836975431455915114496000) * (418484779836975431455915114496000 : Int) = (2683748332568942094711061025814257 : Int) * 418484779836975431455915114496000 * 6538824684952741116498673664 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F04AtanValue.lo)) = N3.frac (2683748332568942094711061025814257) (418484779836975431455915114496000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1992968833317 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (893457205541 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.hi) - (1 : Rat)) = N3.frac (893457205541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (45894520594227399337741 : Int) * (893457205541 : Int) * (8369695596739508629118302289920000 : Int) = (41004790119762286988193947915622881 : Int) * 7612193800686790045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.hi) - (1 : Rat))) = N3.frac (41004790119762286988193947915622881) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (408676542809546319781167104 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (47842019731 : Int) * (408676542809546319781167104 : Int) = (618660963460888746558359375 : Int) * 1522438760137358009 * 34359738368 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082F04AtanValue.hi) = N3.frac (618660963460888746558359375) (408676542809546319781167104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (408676542809546319781167104 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((41004790119762286988193947915622881 : Int) * 408676542809546319781167104 + (618660963460888746558359375 : Int) * 8369695596739508629118302289920000) * (8369695596739508629118302289920000 : Int) = (53674966651441288517709147915622881 : Int) * 8369695596739508629118302289920000 * 408676542809546319781167104 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F04AtanValue.hi)) = N3.frac (53674966651441288517709147915622881) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (418484779836975431455915114496000 : Nat) := by decide +kernel
  have hInt79 : (7051182360403 : Int) * 418484779836975431455915114496000 ≤ (2683748332568942094711061025814257 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2683748332568942094711061025814257 : Int) * 1099511627776 < ((7051182360403 : Int)+1) * 418484779836975431455915114496000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F04AtanValue.lo))) = N3.frac (7051182360403) 1099511627776 := root129_rdn_cert (7051182360403 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8369695596739508629118302289920000 : Nat) := by decide +kernel
  have hInt83 : ((7051182360413 : Int)-1) * 8369695596739508629118302289920000 < (53674966651441288517709147915622881 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (53674966651441288517709147915622881 : Int) * 1099511627776 ≤ (7051182360413 : Int) * 8369695596739508629118302289920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F04AtanValue.hi))) = N3.frac (7051182360413) 1099511627776 := root129_rup_cert (7051182360413 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082F04.g.lo = N3.frac (7051182360403) (1099511627776) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7051182360403 : Int) * 1099511627776 = (7051182360403 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F04AtanValue.lo))) = q11EdgeS005G001082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082F04.g.hi = N3.frac (7051182360413) (1099511627776) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7051182360413 : Int) * 1099511627776 = (7051182360413 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082F04AtanValue.hi))) = q11EdgeS005G001082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082F04.l.lo = N3.frac (498242208329) (274877906944) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (498242208329 : Int) * 274877906944 = (498242208329 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.lo) = q11EdgeS005G001082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082F04.l.hi = N3.frac (1992968833317) (1099511627776) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1992968833317 : Int) * 1099511627776 = (1992968833317 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082F04LogValue.hi) = q11EdgeS005G001082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082F04.a.lo = N3.frac (765472315695) (549755813888) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (765472315695 : Int) * 549755813888 = (765472315695 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082F04AtanValue.lo = q11EdgeS005G001082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082F04.a.hi = N3.frac (47842019731) (34359738368) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (47842019731 : Int) * 34359738368 = (47842019731 : Int) * 34359738368 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082F04AtanValue.hi = q11EdgeS005G001082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082F04_exact : edge (q11EdgeS005G001082X + frequencyEdge 4) q11EdgeS005G001082Y = q11EdgeS005G001082F04 := by
  rw [q11EdgeS005G001082F04U_exact]
  exact q11EdgeS005G001082F04AtU_exact

end Li2Lean.P0.Q11Data
end
