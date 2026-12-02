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

def q11EdgeS005G001082E0U : Rat := ((11639648491136844135241 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082E0LogArgument : Rat := ((203974444548132190720461437460011857098128081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082E0AtanArgument : Rat := ((11639648491136844135241 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082E0U_exact : q11EdgeS005G001082X = q11EdgeS005G001082E0U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E0U = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11639648491136844135241 : Int) * 7612193800686790045000 = (11639648491136844135241 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge6 : q11EdgeS005G001082X = q11EdgeS005G001082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G001082E0LogArgument_exact : q11EdgeS005G001082E0U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082E0LogArgument := by
  have hBridge1 : q11EdgeS005G001082E0U = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11639648491136844135241 : Int) * (11639648491136844135241 : Int) * (57945494459214397845373122565911102025000000 : Int) = (135481416997224212345538937460011857098128081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E0U * q11EdgeS005G001082E0U) = N3.frac (135481416997224212345538937460011857098128081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0U ^ 2) = (q11EdgeS005G001082E0U * q11EdgeS005G001082E0U) := pow_two q11EdgeS005G001082E0U
  have hBridge8 : (q11EdgeS005G001082E0U ^ 2) = N3.frac (135481416997224212345538937460011857098128081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((135481416997224212345538937460011857098128081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (203974444548132190720461437460011857098128081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082E0U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (203974444548132190720461437460011857098128081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082E0LogArgument = N3.frac (203974444548132190720461437460011857098128081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (203974444548132190720461437460011857098128081 : Int) * 57945494459214397845373122565911102025000000 = (203974444548132190720461437460011857098128081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082E0U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082E0AtanArgument_exact : q11EdgeS005G001082E0U / q11EdgeS005G001082Y = q11EdgeS005G001082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G001082E0U = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11639648491136844135241 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (11639648491136844135241 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E0U / q11EdgeS005G001082Y) = N3.frac (11639648491136844135241) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082E0AtanArgument = N3.frac (11639648491136844135241) (8276051446850000000000) := by simp only [q11EdgeS005G001082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11639648491136844135241 : Int) * 8276051446850000000000 = (11639648491136844135241 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082E0U / q11EdgeS005G001082Y) = q11EdgeS005G001082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082E0LogK : Int := 2
def q11EdgeS005G001082E0LogDown : Rat := ((967600137175 : Rat) / 1099511627776)
def q11EdgeS005G001082E0LogUp : Rat := ((120950017147 : Rat) / 137438953472)
def q11EdgeS005G001082E0LogY : Rat := ((-131911490601 : Rat) / 2067111764951)
theorem q11EdgeS005G001082E0LogK_exact : logRed q11EdgeS005G001082E0LogArgument = q11EdgeS005G001082E0LogK := by
  have hBridge1 : q11EdgeS005G001082E0LogArgument = N3.frac (203974444548132190720461437460011857098128081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (15589392182896377607431893758263801350406321 : Int) * 203974444548132190720461437460011857098128081 + (-54876356497181120183397548523606822019523594 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082E0LogArgument.num = (203974444548132190720461437460011857098128081 : Int) ∧ q11EdgeS005G001082E0LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (15589392182896377607431893758263801350406321) (-54876356497181120183397548523606822019523594) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 203974444548132190720461437460011857098128081 := by decide +kernel
  have hInt6 : (203974444548132190720461437460011857098128081 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 203974444548132190720461437460011857098128081 = 147 := N3.log2 hInt5 hInt6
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
  have hInt21 : (203974444548132190720461437460011857098128081 : Int) * 1 * (231781977836857591381492490263644408100000000 : Int) = (203974444548132190720461437460011857098128081 : Int) * 57945494459214397845373122565911102025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082E0LogArgument / pow2z (2 : Int)) = N3.frac (203974444548132190720461437460011857098128081) (231781977836857591381492490263644408100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (203974444548132190720461437460011857098128081 : Int) * 3 ≤ (4 : Int) * 231781977836857591381492490263644408100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (231781977836857591381492490263644408100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 231781977836857591381492490263644408100000000 ≤ (203974444548132190720461437460011857098128081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 145 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 203974444548132190720461437460011857098128081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G001082E0LogDown_exact : rdn (q11EdgeS005G001082E0LogArgument / pow2z q11EdgeS005G001082E0LogK) = q11EdgeS005G001082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G001082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E0LogArgument = N3.frac (203974444548132190720461437460011857098128081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (231781977836857591381492490263644408100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (203974444548132190720461437460011857098128081 : Int) * 1 * (231781977836857591381492490263644408100000000 : Int) = (203974444548132190720461437460011857098128081 : Int) * 57945494459214397845373122565911102025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E0LogArgument / pow2z q11EdgeS005G001082E0LogK) = N3.frac (203974444548132190720461437460011857098128081) (231781977836857591381492490263644408100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (231781977836857591381492490263644408100000000 : Nat) := by decide +kernel
  have hInt17 : (967600137175 : Int) * 231781977836857591381492490263644408100000000 ≤ (203974444548132190720461437460011857098128081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (203974444548132190720461437460011857098128081 : Int) * 1099511627776 < ((967600137175 : Int)+1) * 231781977836857591381492490263644408100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082E0LogArgument / pow2z q11EdgeS005G001082E0LogK)) = N3.frac (967600137175) 1099511627776 := root129_rdn_cert (967600137175 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082E0LogDown = N3.frac (967600137175) (1099511627776) := by simp only [q11EdgeS005G001082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (967600137175 : Int) * 1099511627776 = (967600137175 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082E0LogArgument / pow2z q11EdgeS005G001082E0LogK)) = q11EdgeS005G001082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082E0LogUp_exact : rup (q11EdgeS005G001082E0LogArgument / pow2z q11EdgeS005G001082E0LogK) = q11EdgeS005G001082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G001082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E0LogArgument = N3.frac (203974444548132190720461437460011857098128081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (231781977836857591381492490263644408100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (203974444548132190720461437460011857098128081 : Int) * 1 * (231781977836857591381492490263644408100000000 : Int) = (203974444548132190720461437460011857098128081 : Int) * 57945494459214397845373122565911102025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E0LogArgument / pow2z q11EdgeS005G001082E0LogK) = N3.frac (203974444548132190720461437460011857098128081) (231781977836857591381492490263644408100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (231781977836857591381492490263644408100000000 : Nat) := by decide +kernel
  have hInt17 : ((967600137176 : Int)-1) * 231781977836857591381492490263644408100000000 < (203974444548132190720461437460011857098128081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (203974444548132190720461437460011857098128081 : Int) * 1099511627776 ≤ (967600137176 : Int) * 231781977836857591381492490263644408100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082E0LogArgument / pow2z q11EdgeS005G001082E0LogK)) = N3.frac (967600137176) 1099511627776 := root129_rup_cert (967600137176 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082E0LogUp = N3.frac (120950017147) (137438953472) := by simp only [q11EdgeS005G001082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (967600137176 : Int) * 137438953472 = (120950017147 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082E0LogArgument / pow2z q11EdgeS005G001082E0LogK)) = q11EdgeS005G001082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082E0LogY_exact : logCoordinate q11EdgeS005G001082E0LogDown = q11EdgeS005G001082E0LogY := by
  have hBridge1 : q11EdgeS005G001082E0LogDown = N3.frac (967600137175) (1099511627776) := by simp only [q11EdgeS005G001082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((967600137175 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-131911490601 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082E0LogDown - (1 : Rat)) = N3.frac (-131911490601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((967600137175 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2067111764951 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082E0LogDown + (1 : Rat)) = N3.frac (2067111764951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-131911490601 : Int) * 1099511627776 * (2067111764951 : Int) = (-131911490601 : Int) * 1099511627776 * (2067111764951 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082E0LogDown - (1 : Rat)) / (q11EdgeS005G001082E0LogDown + (1 : Rat))) = N3.frac (-131911490601) (2067111764951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082E0LogDown = ((q11EdgeS005G001082E0LogDown - (1 : Rat)) / (q11EdgeS005G001082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082E0LogDown = N3.frac (-131911490601) (2067111764951) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-131911490601 : Int) * 2067111764951 = (-131911490601 : Int) * 2067111764951 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082E0LogDown = q11EdgeS005G001082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082E0LogH0 : Rat := ((49922715167523671594902172001341214376533723001113460167875233379926481271967163429903853066179150860407244571613699028945892 : Rat) / 49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035)
def q11EdgeS005G001082E0LogH1 : Rat := ((11696142466450981481553793978318533400964118698056975329393860462187990716736744116825813819023842371 : Rat) / 35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105)
def q11EdgeS005G001082E0LogH2 : Rat := ((547705654103093971896928523740989261716373305964477092913699418255974567712 : Rat) / 2730560459092866377979719919949238527471609736253355131248080536844628202035)
def q11EdgeS005G001082E0LogH3 : Rat := ((18316132747424597489731522686342697548964271332261 : Rat) / 127806774658017643775753995294733458111922356773607)
def q11EdgeS005G001082E0LogH4 : Rat := ((4287187937178220035857020 : Rat) / 38456559439189544448291609)
def q11EdgeS005G001082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082E0LogP1 : Rat := ((17400641352577711341201 : Rat) / 4272951048798838272032401)
def q11EdgeS005G001082E0LogP2 : Rat := ((302782319481037483610776754281256258240122401 : Rat) / 18258110665431091967964856470676208301703193824801)
def q11EdgeS005G001082E0LogP3 : Rat := ((5268606549191136797059044098330506580615082768105202072192114343601 : Rat) / 78016013116939039370849140569978243642045992464381575178516586766989377201)
def q11EdgeS005G001082E0LogP4 : Rat := ((91677132990317050858588018743732210688192451491254901757193874090167127992129683462004801 : Rat) / 333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601)
def q11EdgeS005G001082E0LogP5 : Rat := ((1595240911397077210217932290481671609012888812102044478254342190791157468581740075714206730708289334510011106001 : Rat) / 1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001)
def q11EdgeS005G001082E0LogP6 : Rat := ((27758214970179738562516860627477804082909221396392272867390731294245360549991027366053781650678613301622727173188398203561243089647201 : Rat) / 6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401)
theorem q11EdgeS005G001082E0LogH6_exact : hsum (q11EdgeS005G001082E0LogY ^ 2) 6 0 = q11EdgeS005G001082E0LogH6 := by
  have hBridge1 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge8 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082E0LogH5_exact : hsum (q11EdgeS005G001082E0LogY ^ 2) 5 1 = q11EdgeS005G001082E0LogH5 := by
  have hBridge1 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge8 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17400641352577711341201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4272951048798838272032401 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH6)) = q11EdgeS005G001082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 5 0 q11EdgeS005G001082E0LogH6 q11EdgeS005G001082E0LogH5 q11EdgeS005G001082E0LogH6_exact hBridge32
theorem q11EdgeS005G001082E0LogH4_exact : hsum (q11EdgeS005G001082E0LogY ^ 2) 4 2 = q11EdgeS005G001082E0LogH4 := by
  have hBridge1 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge8 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E0LogH4 = N3.frac (4287187937178220035857020) (38456559439189544448291609) := by simp only [q11EdgeS005G001082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17400641352577711341201 : Int) * (1 : Int) * (4272951048798838272032401 : Int) = (1581876486597973758291 : Int) * 4272951048798838272032401 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH5) = N3.frac (1581876486597973758291) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38456559439189544448291609 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4272951048798838272032401 + (1581876486597973758291 : Int) * 9) * (38456559439189544448291609 : Int) = (4287187937178220035857020 : Int) * 9 * 4272951048798838272032401 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH5)) = N3.frac (4287187937178220035857020) (38456559439189544448291609) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38456559439189544448291609 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38456559439189544448291609 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4287187937178220035857020 : Int) * 38456559439189544448291609 = (4287187937178220035857020 : Int) * 38456559439189544448291609 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH5)) = q11EdgeS005G001082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 4 1 q11EdgeS005G001082E0LogH5 q11EdgeS005G001082E0LogH4 q11EdgeS005G001082E0LogH5_exact hBridge32
theorem q11EdgeS005G001082E0LogH3_exact : hsum (q11EdgeS005G001082E0LogY ^ 2) 3 3 = q11EdgeS005G001082E0LogH3 := by
  have hBridge1 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge8 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E0LogH3 = N3.frac (18316132747424597489731522686342697548964271332261) (127806774658017643775753995294733458111922356773607) := by simp only [q11EdgeS005G001082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E0LogH4 = N3.frac (4287187937178220035857020) (38456559439189544448291609) := by simp only [q11EdgeS005G001082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38456559439189544448291609 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18258110665431091967964856470676208301703193824801 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17400641352577711341201 : Int) * (4287187937178220035857020 : Int) * (18258110665431091967964856470676208301703193824801 : Int) = (8288868856215074538095173666641321037296786780 : Int) * 4272951048798838272032401 * 38456559439189544448291609 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH4) = N3.frac (8288868856215074538095173666641321037296786780) (18258110665431091967964856470676208301703193824801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18258110665431091967964856470676208301703193824801 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (127806774658017643775753995294733458111922356773607 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18258110665431091967964856470676208301703193824801 + (8288868856215074538095173666641321037296786780 : Int) * 7) * (127806774658017643775753995294733458111922356773607 : Int) = (18316132747424597489731522686342697548964271332261 : Int) * 7 * 18258110665431091967964856470676208301703193824801 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH4)) = N3.frac (18316132747424597489731522686342697548964271332261) (127806774658017643775753995294733458111922356773607) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127806774658017643775753995294733458111922356773607 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (127806774658017643775753995294733458111922356773607 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18316132747424597489731522686342697548964271332261 : Int) * 127806774658017643775753995294733458111922356773607 = (18316132747424597489731522686342697548964271332261 : Int) * 127806774658017643775753995294733458111922356773607 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH4)) = q11EdgeS005G001082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 3 2 q11EdgeS005G001082E0LogH4 q11EdgeS005G001082E0LogH3 q11EdgeS005G001082E0LogH4_exact hBridge32
theorem q11EdgeS005G001082E0LogH2_exact : hsum (q11EdgeS005G001082E0LogY ^ 2) 2 4 = q11EdgeS005G001082E0LogH2 := by
  have hBridge1 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge8 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E0LogH2 = N3.frac (547705654103093971896928523740989261716373305964477092913699418255974567712) (2730560459092866377979719919949238527471609736253355131248080536844628202035) := by simp only [q11EdgeS005G001082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E0LogH3 = N3.frac (18316132747424597489731522686342697548964271332261) (127806774658017643775753995294733458111922356773607) := by simp only [q11EdgeS005G001082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (127806774658017643775753995294733458111922356773607 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (546112091818573275595943983989847705494321947250671026249616107368925640407 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17400641352577711341201 : Int) * (18316132747424597489731522686342697548964271332261 : Int) * (546112091818573275595943983989847705494321947250671026249616107368925640407 : Int) = (318712456904139260196907950228311244410271742761213332816662177409785461 : Int) * 4272951048798838272032401 * 127806774658017643775753995294733458111922356773607 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH3) = N3.frac (318712456904139260196907950228311244410271742761213332816662177409785461) (546112091818573275595943983989847705494321947250671026249616107368925640407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (546112091818573275595943983989847705494321947250671026249616107368925640407 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2730560459092866377979719919949238527471609736253355131248080536844628202035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 546112091818573275595943983989847705494321947250671026249616107368925640407 + (318712456904139260196907950228311244410271742761213332816662177409785461 : Int) * 5) * (2730560459092866377979719919949238527471609736253355131248080536844628202035 : Int) = (547705654103093971896928523740989261716373305964477092913699418255974567712 : Int) * 5 * 546112091818573275595943983989847705494321947250671026249616107368925640407 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH3)) = N3.frac (547705654103093971896928523740989261716373305964477092913699418255974567712) (2730560459092866377979719919949238527471609736253355131248080536844628202035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2730560459092866377979719919949238527471609736253355131248080536844628202035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2730560459092866377979719919949238527471609736253355131248080536844628202035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (547705654103093971896928523740989261716373305964477092913699418255974567712 : Int) * 2730560459092866377979719919949238527471609736253355131248080536844628202035 = (547705654103093971896928523740989261716373305964477092913699418255974567712 : Int) * 2730560459092866377979719919949238527471609736253355131248080536844628202035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH3)) = q11EdgeS005G001082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 2 3 q11EdgeS005G001082E0LogH3 q11EdgeS005G001082E0LogH2 q11EdgeS005G001082E0LogH3_exact hBridge32
theorem q11EdgeS005G001082E0LogH1_exact : hsum (q11EdgeS005G001082E0LogY ^ 2) 1 5 = q11EdgeS005G001082E0LogH1 := by
  have hBridge1 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge8 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E0LogH1 = N3.frac (11696142466450981481553793978318533400964118698056975329393860462187990716736744116825813819023842371) (35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105) := by simp only [q11EdgeS005G001082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E0LogH2 = N3.frac (547705654103093971896928523740989261716373305964477092913699418255974567712) (2730560459092866377979719919949238527471609736253355131248080536844628202035) := by simp only [q11EdgeS005G001082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2730560459092866377979719919949238527471609736253355131248080536844628202035 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11667551177489500717934153309040861148170940550898297929878276872211551508033173165550409081894136035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17400641352577711341201 : Int) * (547705654103093971896928523740989261716373305964477092913699418255974567712 : Int) * (11667551177489500717934153309040861148170940550898297929878276872211551508033173165550409081894136035 : Int) = (9530429653826921206546889759224084264392715719559133171861196658813069567856983758468245709902112 : Int) * 4272951048798838272032401 * 2730560459092866377979719919949238527471609736253355131248080536844628202035 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH2) = N3.frac (9530429653826921206546889759224084264392715719559133171861196658813069567856983758468245709902112) (11667551177489500717934153309040861148170940550898297929878276872211551508033173165550409081894136035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11667551177489500717934153309040861148170940550898297929878276872211551508033173165550409081894136035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11667551177489500717934153309040861148170940550898297929878276872211551508033173165550409081894136035 + (9530429653826921206546889759224084264392715719559133171861196658813069567856983758468245709902112 : Int) * 3) * (35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105 : Int) = (11696142466450981481553793978318533400964118698056975329393860462187990716736744116825813819023842371 : Int) * 3 * 11667551177489500717934153309040861148170940550898297929878276872211551508033173165550409081894136035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH2)) = N3.frac (11696142466450981481553793978318533400964118698056975329393860462187990716736744116825813819023842371) (35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11696142466450981481553793978318533400964118698056975329393860462187990716736744116825813819023842371 : Int) * 35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105 = (11696142466450981481553793978318533400964118698056975329393860462187990716736744116825813819023842371 : Int) * 35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH2)) = q11EdgeS005G001082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 1 4 q11EdgeS005G001082E0LogH2 q11EdgeS005G001082E0LogH1 q11EdgeS005G001082E0LogH2_exact hBridge32
theorem q11EdgeS005G001082E0LogH0_exact : hsum (q11EdgeS005G001082E0LogY ^ 2) 0 6 = q11EdgeS005G001082E0LogH0 := by
  have hBridge1 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge8 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E0LogH0 = N3.frac (49922715167523671594902172001341214376533723001113460167875233379926481271967163429903853066179150860407244571613699028945892) (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035) := by simp only [q11EdgeS005G001082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E0LogH1 = N3.frac (11696142466450981481553793978318533400964118698056975329393860462187990716736744116825813819023842371) (35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105) := by simp only [q11EdgeS005G001082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17400641352577711341201 : Int) * (11696142466450981481553793978318533400964118698056975329393860462187990716736744116825813819023842371 : Int) * (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 : Int) = (67840126755789071733360847123283106695151292643837634629408695541174559849809059347014432214042900989012969818915607275857 : Int) * 4272951048798838272032401 * 35002653532468502153802459927122583444512821652694893789634830616634654524099519496651227245682408105 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH1) = N3.frac (67840126755789071733360847123283106695151292643837634629408695541174559849809059347014432214042900989012969818915607275857) (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 + (67840126755789071733360847123283106695151292643837634629408695541174559849809059347014432214042900989012969818915607275857 : Int) * 1) * (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 : Int) = (49922715167523671594902172001341214376533723001113460167875233379926481271967163429903853066179150860407244571613699028945892 : Int) * 1 * 49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH1)) = N3.frac (49922715167523671594902172001341214376533723001113460167875233379926481271967163429903853066179150860407244571613699028945892) (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49922715167523671594902172001341214376533723001113460167875233379926481271967163429903853066179150860407244571613699028945892 : Int) * 49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 = (49922715167523671594902172001341214376533723001113460167875233379926481271967163429903853066179150860407244571613699028945892 : Int) * 49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082E0LogY ^ 2) * q11EdgeS005G001082E0LogH1)) = q11EdgeS005G001082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 0 5 q11EdgeS005G001082E0LogH1 q11EdgeS005G001082E0LogH0 q11EdgeS005G001082E0LogH1_exact hBridge32
theorem q11EdgeS005G001082E0LogP0_exact : (q11EdgeS005G001082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082E0LogP0 := by
  have hBridge1 : q11EdgeS005G001082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082E0LogP1_exact : (q11EdgeS005G001082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082E0LogP1 := by
  have hBridge1 : q11EdgeS005G001082E0LogP1 = N3.frac (17400641352577711341201) (4272951048798838272032401) := by simp only [q11EdgeS005G001082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge10 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (17400641352577711341201 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 1 * 4272951048798838272032401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E0LogP0 * (q11EdgeS005G001082E0LogY ^ 2)) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17400641352577711341201 : Int) * 4272951048798838272032401 = (17400641352577711341201 : Int) * 4272951048798838272032401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E0LogP0 * (q11EdgeS005G001082E0LogY ^ 2)) = q11EdgeS005G001082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 0 q11EdgeS005G001082E0LogP0 q11EdgeS005G001082E0LogP1 q11EdgeS005G001082E0LogP0_exact hBridge19
theorem q11EdgeS005G001082E0LogP2_exact : (q11EdgeS005G001082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082E0LogP2 := by
  have hBridge1 : q11EdgeS005G001082E0LogP2 = N3.frac (302782319481037483610776754281256258240122401) (18258110665431091967964856470676208301703193824801) := by simp only [q11EdgeS005G001082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E0LogP1 = N3.frac (17400641352577711341201) (4272951048798838272032401) := by simp only [q11EdgeS005G001082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge10 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge9.trans hBridge8
  have hInt11 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18258110665431091967964856470676208301703193824801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17400641352577711341201 : Int) * (17400641352577711341201 : Int) * (18258110665431091967964856470676208301703193824801 : Int) = (302782319481037483610776754281256258240122401 : Int) * 4272951048798838272032401 * 4272951048798838272032401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E0LogP1 * (q11EdgeS005G001082E0LogY ^ 2)) = N3.frac (302782319481037483610776754281256258240122401) (18258110665431091967964856470676208301703193824801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18258110665431091967964856470676208301703193824801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18258110665431091967964856470676208301703193824801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (302782319481037483610776754281256258240122401 : Int) * 18258110665431091967964856470676208301703193824801 = (302782319481037483610776754281256258240122401 : Int) * 18258110665431091967964856470676208301703193824801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E0LogP1 * (q11EdgeS005G001082E0LogY ^ 2)) = q11EdgeS005G001082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 1 q11EdgeS005G001082E0LogP1 q11EdgeS005G001082E0LogP2 q11EdgeS005G001082E0LogP1_exact hBridge19
theorem q11EdgeS005G001082E0LogP3_exact : (q11EdgeS005G001082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082E0LogP3 := by
  have hBridge1 : q11EdgeS005G001082E0LogP3 = N3.frac (5268606549191136797059044098330506580615082768105202072192114343601) (78016013116939039370849140569978243642045992464381575178516586766989377201) := by simp only [q11EdgeS005G001082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E0LogP2 = N3.frac (302782319481037483610776754281256258240122401) (18258110665431091967964856470676208301703193824801) := by simp only [q11EdgeS005G001082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge10 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge9.trans hBridge8
  have hInt11 : (18258110665431091967964856470676208301703193824801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (78016013116939039370849140569978243642045992464381575178516586766989377201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (302782319481037483610776754281256258240122401 : Int) * (17400641352577711341201 : Int) * (78016013116939039370849140569978243642045992464381575178516586766989377201 : Int) = (5268606549191136797059044098330506580615082768105202072192114343601 : Int) * 18258110665431091967964856470676208301703193824801 * 4272951048798838272032401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E0LogP2 * (q11EdgeS005G001082E0LogY ^ 2)) = N3.frac (5268606549191136797059044098330506580615082768105202072192114343601) (78016013116939039370849140569978243642045992464381575178516586766989377201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78016013116939039370849140569978243642045992464381575178516586766989377201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (78016013116939039370849140569978243642045992464381575178516586766989377201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5268606549191136797059044098330506580615082768105202072192114343601 : Int) * 78016013116939039370849140569978243642045992464381575178516586766989377201 = (5268606549191136797059044098330506580615082768105202072192114343601 : Int) * 78016013116939039370849140569978243642045992464381575178516586766989377201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E0LogP2 * (q11EdgeS005G001082E0LogY ^ 2)) = q11EdgeS005G001082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 2 q11EdgeS005G001082E0LogP2 q11EdgeS005G001082E0LogP3 q11EdgeS005G001082E0LogP2_exact hBridge19
theorem q11EdgeS005G001082E0LogP4_exact : (q11EdgeS005G001082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082E0LogP4 := by
  have hBridge1 : q11EdgeS005G001082E0LogP4 = N3.frac (91677132990317050858588018743732210688192451491254901757193874090167127992129683462004801) (333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601) := by simp only [q11EdgeS005G001082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E0LogP3 = N3.frac (5268606549191136797059044098330506580615082768105202072192114343601) (78016013116939039370849140569978243642045992464381575178516586766989377201) := by simp only [q11EdgeS005G001082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge10 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge9.trans hBridge8
  have hInt11 : (78016013116939039370849140569978243642045992464381575178516586766989377201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5268606549191136797059044098330506580615082768105202072192114343601 : Int) * (17400641352577711341201 : Int) * (333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601 : Int) = (91677132990317050858588018743732210688192451491254901757193874090167127992129683462004801 : Int) * 78016013116939039370849140569978243642045992464381575178516586766989377201 * 4272951048798838272032401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E0LogP3 * (q11EdgeS005G001082E0LogY ^ 2)) = N3.frac (91677132990317050858588018743732210688192451491254901757193874090167127992129683462004801) (333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (91677132990317050858588018743732210688192451491254901757193874090167127992129683462004801 : Int) * 333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601 = (91677132990317050858588018743732210688192451491254901757193874090167127992129683462004801 : Int) * 333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E0LogP3 * (q11EdgeS005G001082E0LogY ^ 2)) = q11EdgeS005G001082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 3 q11EdgeS005G001082E0LogP3 q11EdgeS005G001082E0LogP4 q11EdgeS005G001082E0LogP3_exact hBridge19
theorem q11EdgeS005G001082E0LogP5_exact : (q11EdgeS005G001082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082E0LogP5 := by
  have hBridge1 : q11EdgeS005G001082E0LogP5 = N3.frac (1595240911397077210217932290481671609012888812102044478254342190791157468581740075714206730708289334510011106001) (1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001) := by simp only [q11EdgeS005G001082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E0LogP4 = N3.frac (91677132990317050858588018743732210688192451491254901757193874090167127992129683462004801) (333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601) := by simp only [q11EdgeS005G001082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge10 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge9.trans hBridge8
  have hInt11 : (333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (91677132990317050858588018743732210688192451491254901757193874090167127992129683462004801 : Int) * (17400641352577711341201 : Int) * (1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001 : Int) = (1595240911397077210217932290481671609012888812102044478254342190791157468581740075714206730708289334510011106001 : Int) * 333358605071128591940975808829738889947741158597094226567950767777472900229519233301440259482689601 * 4272951048798838272032401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E0LogP4 * (q11EdgeS005G001082E0LogY ^ 2)) = N3.frac (1595240911397077210217932290481671609012888812102044478254342190791157468581740075714206730708289334510011106001) (1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1595240911397077210217932290481671609012888812102044478254342190791157468581740075714206730708289334510011106001 : Int) * 1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001 = (1595240911397077210217932290481671609012888812102044478254342190791157468581740075714206730708289334510011106001 : Int) * 1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E0LogP4 * (q11EdgeS005G001082E0LogY ^ 2)) = q11EdgeS005G001082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 4 q11EdgeS005G001082E0LogP4 q11EdgeS005G001082E0LogP5 q11EdgeS005G001082E0LogP4_exact hBridge19
theorem q11EdgeS005G001082E0LogP6_exact : (q11EdgeS005G001082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082E0LogP6 := by
  have hBridge1 : q11EdgeS005G001082E0LogP6 = N3.frac (27758214970179738562516860627477804082909221396392272867390731294245360549991027366053781650678613301622727173188398203561243089647201) (6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401) := by simp only [q11EdgeS005G001082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E0LogP5 = N3.frac (1595240911397077210217932290481671609012888812102044478254342190791157468581740075714206730708289334510011106001) (1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001) := by simp only [q11EdgeS005G001082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge10 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge9.trans hBridge8
  have hInt11 : (1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1595240911397077210217932290481671609012888812102044478254342190791157468581740075714206730708289334510011106001 : Int) * (17400641352577711341201 : Int) * (6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401 : Int) = (27758214970179738562516860627477804082909221396392272867390731294245360549991027366053781650678613301622727173188398203561243089647201 : Int) * 1424425001164796643519108890120512321995387763099132072378452133839580191774781553444481103827574513126235188622708097762001 * 4272951048798838272032401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E0LogP5 * (q11EdgeS005G001082E0LogY ^ 2)) = N3.frac (27758214970179738562516860627477804082909221396392272867390731294245360549991027366053781650678613301622727173188398203561243089647201) (6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27758214970179738562516860627477804082909221396392272867390731294245360549991027366053781650678613301622727173188398203561243089647201 : Int) * 6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401 = (27758214970179738562516860627477804082909221396392272867390731294245360549991027366053781650678613301622727173188398203561243089647201 : Int) * 6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E0LogP5 * (q11EdgeS005G001082E0LogY ^ 2)) = q11EdgeS005G001082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0LogY ^ 2) 5 q11EdgeS005G001082E0LogP5 q11EdgeS005G001082E0LogP6 q11EdgeS005G001082E0LogP5_exact hBridge19
def q11EdgeS005G001082E0LogPositive : QI := ⟨((1383726473303 : Rat) / 1099511627776), ((1383726473305 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082E0LogPositive_exact : logPos q11EdgeS005G001082E0LogArgument q11EdgeS005G001082E0LogK = q11EdgeS005G001082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082E0LogArgument q11EdgeS005G001082E0LogK q11EdgeS005G001082E0LogDown q11EdgeS005G001082E0LogUp q11EdgeS005G001082E0LogY q11EdgeS005G001082E0LogH0 q11EdgeS005G001082E0LogP6 q11EdgeS005G001082E0LogPositive
    q11EdgeS005G001082E0LogDown_exact q11EdgeS005G001082E0LogUp_exact q11EdgeS005G001082E0LogY_exact q11EdgeS005G001082E0LogH0_exact q11EdgeS005G001082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E0LogDown = N3.frac (967600137175) (1099511627776) := by simp only [q11EdgeS005G001082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082E0LogUp = N3.frac (120950017147) (137438953472) := by simp only [q11EdgeS005G001082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082E0LogY = N3.frac (-131911490601) (2067111764951) := by simp only [q11EdgeS005G001082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082E0LogH0 = N3.frac (49922715167523671594902172001341214376533723001113460167875233379926481271967163429903853066179150860407244571613699028945892) (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035) := by simp only [q11EdgeS005G001082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082E0LogP6 = N3.frac (27758214970179738562516860627477804082909221396392272867390731294245360549991027366053781650678613301622727173188398203561243089647201) (6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401) := by simp only [q11EdgeS005G001082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (967600137175 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2067111764951 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-131911490601 : Int) * 1 < (0 : Int) * 2067111764951 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G001082E0LogY) = N3.frac (131911490601) (2067111764951) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-131911490601) (2067111764951))
  have hInt18 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-131911490601 : Int) * (49922715167523671594902172001341214376533723001113460167875233379926481271967163429903853066179150860407244571613699028945892 : Int) * (103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285 : Int) = (-6585379772597198946035948541469406959624054276620915713469261730136853496378099003564393036072976089704771305340728730859638859495561092 : Int) * 2067111764951 * 49854875040767882523168811154217931269838571708469622533245824684385306712117354370556838633965107959418231601794783421670035 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0) = N3.frac (-6585379772597198946035948541469406959624054276620915713469261730136853496378099003564393036072976089704771305340728730859638859495561092) (103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6585379772597198946035948541469406959624054276620915713469261730136853496378099003564393036072976089704771305340728730859638859495561092 : Int) * (103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285 : Int) = (-13170759545194397892071897082938813919248108553241831426938523460273706992756198007128786072145952179409542610681457461719277718991122184 : Int) * 1 * 103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0)) = N3.frac (-13170759545194397892071897082938813919248108553241831426938523460273706992756198007128786072145952179409542610681457461719277718991122184) (103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12581472248787748221612738959202398721141704819635877919695740943670787498840394659711306163569361107783230169564858398158549582074992328068791908744955156639351 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (131911490601 : Int) * (27758214970179738562516860627477804082909221396392272867390731294245360549991027366053781650678613301622727173188398203561243089647201 : Int) * (12581472248787748221612738959202398721141704819635877919695740943670787498840394659711306163569361107783230169564858398158549582074992328068791908744955156639351 : Int) = (3661627513139402078670080111565565315618799182966427397655839770515363443577997597031537204673998163808719953554028688831314202547872955117457801 : Int) * 2067111764951 * 6086498302662404245202095672469505493377476175707109988948947486218427055232351011952994889540990957192263247781998520674989970650216311177858594401 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) = N3.frac (3661627513139402078670080111565565315618799182966427397655839770515363443577997597031537204673998163808719953554028688831314202547872955117457801) (12581472248787748221612738959202398721141704819635877919695740943670787498840394659711306163569361107783230169564858398158549582074992328068791908744955156639351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2067111764951 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-131911490601 : Int) * (-131911490601 : Int) * (4272951048798838272032401 : Int) = (17400641352577711341201 : Int) * 2067111764951 * 2067111764951 := by decide +kernel
  have hBridge37 : (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) = N3.frac (17400641352577711341201) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G001082E0LogY ^ 2) = (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogY) := pow_two q11EdgeS005G001082E0LogY
  have hBridge39 : (q11EdgeS005G001082E0LogY ^ 2) = N3.frac (17400641352577711341201) (4272951048798838272032401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4272951048798838272032401 - (17400641352577711341201 : Int) * 1) * (4272951048798838272032401 : Int) = (4255550407446260560691200 : Int) * 1 * 4272951048798838272032401 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2)) = N3.frac (4255550407446260560691200) (4272951048798838272032401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12581472248787748221612738959202398721141704819635877919695740943670787498840394659711306163569361107783230169564858398158549582074992328068791908744955156639351 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4272951048798838272032401 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (12530237005559275759689206831380901300429890079549177664684034883361363576802287556139016039412463558563161189729723648717423713047808916804079817414138868531200 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4255550407446260560691200 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3661627513139402078670080111565565315618799182966427397655839770515363443577997597031537204673998163808719953554028688831314202547872955117457801 : Int) * 4272951048798838272032401 * (12530237005559275759689206831380901300429890079549177664684034883361363576802287556139016039412463558563161189729723648717423713047808916804079817414138868531200 : Int) = (3661627513139402078670080111565565315618799182966427397655839770515363443577997597031537204673998163808719953554028688831314202547872955117457801 : Int) * 12581472248787748221612738959202398721141704819635877919695740943670787498840394659711306163569361107783230169564858398158549582074992328068791908744955156639351 * (4255550407446260560691200 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2))) = N3.frac (3661627513139402078670080111565565315618799182966427397655839770515363443577997597031537204673998163808719953554028688831314202547872955117457801) (12530237005559275759689206831380901300429890079549177664684034883361363576802287556139016039412463558563161189729723648717423713047808916804079817414138868531200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12530237005559275759689206831380901300429890079549177664684034883361363576802287556139016039412463558563161189729723648717423713047808916804079817414138868531200 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3661627513139402078670080111565565315618799182966427397655839770515363443577997597031537204673998163808719953554028688831314202547872955117457801 : Int) * (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) = (3661627513139402078670080111565565315618799182966427397655839770515363443577997597031537204673998163808719953554028688831314202547872955117457801 : Int) * 1 * 12530237005559275759689206831380901300429890079549177664684034883361363576802287556139016039412463558563161189729723648717423713047808916804079817414138868531200 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2)))) = N3.frac (3661627513139402078670080111565565315618799182966427397655839770515363443577997597031537204673998163808719953554028688831314202547872955117457801) (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G001082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G001082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G001082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G001082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((120950017147 : Int) * 1099511627776 - (967600137175 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G001082E0LogUp - q11EdgeS005G001082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (967600137175 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (967600137175 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (967600137175 : Int) = (1 : Int) * 1099511627776 * (967600137175 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082E0LogUp - q11EdgeS005G001082E0LogDown) / q11EdgeS005G001082E0LogDown) = N3.frac (1) (967600137175) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-13170759545194397892071897082938813919248108553241831426938523460273706992756198007128786072145952179409542610681457461719277718991122184 : Int) * 6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 - (3661627513139402078670080111565565315618799182966427397655839770515363443577997597031537204673998163808719953554028688831314202547872955117457801 : Int) * 103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285) * (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) = (-800697587841842881385997853893215448732229998376675915673874486646808521149444431543643258144195578504237331583208436573769329139899523810213897419054070223241 : Int) * 103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285 * 6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2))))) = N3.frac (-800697587841842881385997853893215448732229998376675915673874486646808521149444431543643258144195578504237331583208436573769329139899523810213897419054070223241) (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G001082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-800697587841842881385997853893215448732229998376675915673874486646808521149444431543643258144195578504237331583208436573769329139899523810213897419054070223241 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600) * (119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000 : Int) = (150386826788129060200331988374877785653533363762404722778879411985324038493529793521476710254764413605142983878121960926721181593080491414128056040768113379621045600629979483 : Int) * 6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2))))) + ((q11EdgeS005G001082E0LogK : Rat) * L2.lo)) = N3.frac (150386826788129060200331988374877785653533363762404722778879411985324038493529793521476710254764413605142983878121960926721181593080491414128056040768113379621045600629979483) (119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-13170759545194397892071897082938813919248108553241831426938523460273706992756198007128786072145952179409542610681457461719277718991122184 : Int) * 6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 + (3661627513139402078670080111565565315618799182966427397655839770515363443577997597031537204673998163808719953554028688831314202547872955117457801 : Int) * 103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285) * (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) = (-800697587841835558130971575089058108572006867246044678075508553792013209469903400816756102149001515429827983586880819133862221082521861181808801673143835307639 : Int) * 103055598736933255720782508374311843355288022597151616869866536338091233888216371251158460377318518169344278809553298578073140908799943285 * 6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2))))) = N3.frac (-800697587841835558130971575089058108572006867246044678075508553792013209469903400816756102149001515429827983586880819133862221082521861181808801673143835307639) (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (967600137175 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-800697587841835558130971575089058108572006867246044678075508553792013209469903400816756102149001515429827983586880819133862221082521861181808801673143835307639 : Int) * 967600137175 + (1 : Int) * 6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600) * (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) = (-800697587835360653609904388025753832004286412023678514462759385485404223336591072425600152664449905801532013126172021441493950750007155731396250724342302125687 : Int) * 6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 * 967600137175 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2))))) + ((q11EdgeS005G001082E0LogUp - q11EdgeS005G001082E0LogDown) / q11EdgeS005G001082E0LogDown)) = N3.frac (-800697587835360653609904388025753832004286412023678514462759385485404223336591072425600152664449905801532013126172021441493950750007155731396250724342302125687) (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G001082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-800697587835360653609904388025753832004286412023678514462759385485404223336591072425600152664449905801532013126172021441493950750007155731396250724342302125687 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600) * (119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000 : Int) = (150386826788252698883434094524036661929313713363852368014161260725729187485639805461505939782362755742648407128252592920793877126444255065547410868796974940716437442850555557 : Int) * 6265118502779637879844603415690450650214945039774588832342017441680681788401143778069508019706231779281580594864861824358711856523904458402039908707069434265600 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2))))) + ((q11EdgeS005G001082E0LogUp - q11EdgeS005G001082E0LogDown) / q11EdgeS005G001082E0LogDown)) + ((q11EdgeS005G001082E0LogK : Rat) * L2.hi)) = N3.frac (150386826788252698883434094524036661929313713363852368014161260725729187485639805461505939782362755742648407128252592920793877126444255065547410868796974940716437442850555557) (119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1383726473303 : Int) * 119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000 ≤ (150386826788129060200331988374877785653533363762404722778879411985324038493529793521476710254764413605142983878121960926721181593080491414128056040768113379621045600629979483 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (150386826788129060200331988374877785653533363762404722778879411985324038493529793521476710254764413605142983878121960926721181593080491414128056040768113379621045600629979483 : Int) * 1099511627776 < ((1383726473303 : Int)+1) * 119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2))))) + ((q11EdgeS005G001082E0LogK : Rat) * L2.lo))) = N3.frac (1383726473303) 1099511627776 := root129_rdn_cert (1383726473303 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1383726473305 : Int)-1) * 119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000 < (150386826788252698883434094524036661929313713363852368014161260725729187485639805461505939782362755742648407128252592920793877126444255065547410868796974940716437442850555557 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (150386826788252698883434094524036661929313713363852368014161260725729187485639805461505939782362755742648407128252592920793877126444255065547410868796974940716437442850555557 : Int) * 1099511627776 ≤ (1383726473305 : Int) * 119497652106850392910854404748734486583994770808688904425468777497876773612997890054121170419811854920989620110795246588873135691145028274575040983334912000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2))))) + ((q11EdgeS005G001082E0LogUp - q11EdgeS005G001082E0LogDown) / q11EdgeS005G001082E0LogDown)) + ((q11EdgeS005G001082E0LogK : Rat) * L2.hi))) = N3.frac (1383726473305) 1099511627776 := root129_rup_cert (1383726473305 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G001082E0LogPositive.lo = N3.frac (1383726473303) (1099511627776) := by simp only [q11EdgeS005G001082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G001082E0LogPositive.hi = N3.frac (1383726473305) (1099511627776) := by simp only [q11EdgeS005G001082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1383726473303 : Int) * 1099511627776 = (1383726473303 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2))))) + ((q11EdgeS005G001082E0LogK : Rat) * L2.lo))) = q11EdgeS005G001082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1383726473305 : Int) * 1099511627776 = (1383726473305 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G001082E0LogY * q11EdgeS005G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082E0LogY) * q11EdgeS005G001082E0LogP6) / ((1 : Rat) - (q11EdgeS005G001082E0LogY ^ 2))))) + ((q11EdgeS005G001082E0LogUp - q11EdgeS005G001082E0LogDown) / q11EdgeS005G001082E0LogDown)) + ((q11EdgeS005G001082E0LogK : Rat) * L2.hi))) = q11EdgeS005G001082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G001082E0LogValue : QI := ⟨((1383726473303 : Rat) / 1099511627776), ((1383726473305 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082E0LogValue_exact : logI q11EdgeS005G001082E0LogArgument = q11EdgeS005G001082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082E0LogArgument q11EdgeS005G001082E0LogK q11EdgeS005G001082E0LogPositive q11EdgeS005G001082E0LogValue q11EdgeS005G001082E0LogK_exact q11EdgeS005G001082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E0LogArgument = N3.frac (203974444548132190720461437460011857098128081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (203974444548132190720461437460011857098128081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082E0LogPositive.lo = N3.frac (1383726473303) (1099511627776) := by simp only [q11EdgeS005G001082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082E0LogPositive.hi = N3.frac (1383726473305) (1099511627776) := by simp only [q11EdgeS005G001082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082E0LogValue.lo = N3.frac (1383726473303) (1099511627776) := by simp only [q11EdgeS005G001082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082E0LogValue.hi = N3.frac (1383726473305) (1099511627776) := by simp only [q11EdgeS005G001082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1383726473303 : Int) * 1099511627776 = (1383726473303 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082E0LogPositive.lo = q11EdgeS005G001082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1383726473305 : Int) * 1099511627776 = (1383726473305 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082E0LogPositive.hi = q11EdgeS005G001082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082E0AtanMagnitude : Rat := ((11639648491136844135241 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082E0AtanReduced : Rat := ((8276051446850000000000 : Rat) / 11639648491136844135241)
def q11EdgeS005G001082E0AtanRatio : Rat := ((-1814739686010532405723 : Rat) / 71386748305097376540964)
def q11EdgeS005G001082E0AtanDown : Rat := ((-27950949351 : Rat) / 1099511627776)
def q11EdgeS005G001082E0AtanUp : Rat := ((-13975474675 : Rat) / 549755813888)
def q11EdgeS005G001082E0AtanIndex : Nat := 3
theorem q11EdgeS005G001082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082E0AtanArgument = q11EdgeS005G001082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082E0AtanArgument = N3.frac (11639648491136844135241) (8276051446850000000000) := by simp only [q11EdgeS005G001082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (11639648491136844135241 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082E0AtanMagnitude = N3.frac (11639648491136844135241) (8276051446850000000000) := by simp only [q11EdgeS005G001082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11639648491136844135241 : Int) * 8276051446850000000000 = (11639648491136844135241 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082E0AtanArgument = q11EdgeS005G001082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082E0AtanMagnitude = q11EdgeS005G001082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G001082E0AtanMagnitude = N3.frac (11639648491136844135241) (8276051446850000000000) := by simp only [q11EdgeS005G001082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8276051446850000000000 < (11639648491136844135241 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11639648491136844135241 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11639648491136844135241 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8276051446850000000000 * (11639648491136844135241 : Int) = (8276051446850000000000 : Int) * 1 * (11639648491136844135241 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G001082E0AtanMagnitude) = N3.frac (8276051446850000000000) (11639648491136844135241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G001082E0AtanReduced = N3.frac (8276051446850000000000) (11639648491136844135241) := by simp only [q11EdgeS005G001082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (11639648491136844135241 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11639648491136844135241 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8276051446850000000000 : Int) * 11639648491136844135241 = (8276051446850000000000 : Int) * 11639648491136844135241 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G001082E0AtanMagnitude) = q11EdgeS005G001082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G001082E0AtanIndex_exact : atIdx q11EdgeS005G001082E0AtanReduced = q11EdgeS005G001082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G001082E0AtanReduced = N3.frac (8276051446850000000000) (11639648491136844135241) := by simp only [q11EdgeS005G001082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (11639648491136844135241 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 11639648491136844135241 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (11639648491136844135241 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 11639648491136844135241 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (11639648491136844135241 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 11639648491136844135241 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G001082E0AtanIndex]
theorem q11EdgeS005G001082E0AtanRatio_exact : (q11EdgeS005G001082E0AtanReduced - (q11EdgeS005G001082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082E0AtanReduced * ((q11EdgeS005G001082E0AtanIndex : Rat) / 4)) = q11EdgeS005G001082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G001082E0AtanReduced = N3.frac (8276051446850000000000) (11639648491136844135241) := by simp only [q11EdgeS005G001082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G001082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G001082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G001082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11639648491136844135241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46558593964547376540964 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8276051446850000000000 : Int) * 4 - (3 : Int) * 11639648491136844135241) * (46558593964547376540964 : Int) = (-1814739686010532405723 : Int) * 11639648491136844135241 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082E0AtanReduced - ((q11EdgeS005G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1814739686010532405723) (46558593964547376540964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11639648491136844135241 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11639648491136844135241 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8276051446850000000000 : Int) * (3 : Int) * (11639648491136844135241 : Int) = (6207038585137500000000 : Int) * 11639648491136844135241 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082E0AtanReduced * ((q11EdgeS005G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (6207038585137500000000) (11639648491136844135241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11639648491136844135241 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11639648491136844135241 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11639648491136844135241 + (6207038585137500000000 : Int) * 1) * (11639648491136844135241 : Int) = (17846687076274344135241 : Int) * 1 * 11639648491136844135241 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082E0AtanReduced * ((q11EdgeS005G001082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (17846687076274344135241) (11639648491136844135241) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46558593964547376540964 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11639648491136844135241 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (71386748305097376540964 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17846687076274344135241 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1814739686010532405723 : Int) * 11639648491136844135241 * (71386748305097376540964 : Int) = (-1814739686010532405723 : Int) * 46558593964547376540964 * (17846687076274344135241 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082E0AtanReduced - ((q11EdgeS005G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082E0AtanReduced * ((q11EdgeS005G001082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1814739686010532405723) (71386748305097376540964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082E0AtanRatio = N3.frac (-1814739686010532405723) (71386748305097376540964) := by simp only [q11EdgeS005G001082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (71386748305097376540964 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (71386748305097376540964 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1814739686010532405723 : Int) * 71386748305097376540964 = (-1814739686010532405723 : Int) * 71386748305097376540964 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082E0AtanReduced - ((q11EdgeS005G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082E0AtanReduced * ((q11EdgeS005G001082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082E0AtanDown_exact : rdn q11EdgeS005G001082E0AtanRatio = q11EdgeS005G001082E0AtanDown := by
  have hBridge1 : q11EdgeS005G001082E0AtanRatio = N3.frac (-1814739686010532405723) (71386748305097376540964) := by simp only [q11EdgeS005G001082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (71386748305097376540964 : Nat) := by decide +kernel
  have hInt3 : (-27950949351 : Int) * 71386748305097376540964 ≤ (-1814739686010532405723 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1814739686010532405723 : Int) * 1099511627776 < ((-27950949351 : Int)+1) * 71386748305097376540964 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082E0AtanRatio) = N3.frac (-27950949351) 1099511627776 := root129_rdn_cert (-27950949351 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-27950949351 : Int) * 1099511627776 = (-27950949351 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082E0AtanRatio) = q11EdgeS005G001082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082E0AtanUp_exact : rup q11EdgeS005G001082E0AtanRatio = q11EdgeS005G001082E0AtanUp := by
  have hBridge1 : q11EdgeS005G001082E0AtanRatio = N3.frac (-1814739686010532405723) (71386748305097376540964) := by simp only [q11EdgeS005G001082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (71386748305097376540964 : Nat) := by decide +kernel
  have hInt3 : ((-27950949350 : Int)-1) * 71386748305097376540964 < (-1814739686010532405723 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1814739686010532405723 : Int) * 1099511627776 ≤ (-27950949350 : Int) * 71386748305097376540964 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082E0AtanRatio) = N3.frac (-27950949350) 1099511627776 := root129_rup_cert (-27950949350 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082E0AtanUp = N3.frac (-13975474675) (549755813888) := by simp only [q11EdgeS005G001082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-27950949350 : Int) * 549755813888 = (-13975474675 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082E0AtanRatio) = q11EdgeS005G001082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082E0AtanH0 : Rat := ((993952129586016940981476126387356940510348656554205026880503075397850215507395052663907710764433580643232769127351777898317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G001082E0AtanH1 : Rat := ((822036292988209073258830213624914541165114438075545272090419122879187018156582213206694006301439529 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G001082E0AtanH2 : Rat := ((135984456189945021159959987614647969006734012597005210019675635894520061677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G001082E0AtanH3 : Rat := ((16068441731795430238575961269958338357989979474215 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G001082E0AtanH4 : Rat := ((13291152715634321415877127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G001082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082E0AtanP1 : Rat := ((781255569622167321201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G001082E0AtanP2 : Rat := ((610360265065657130463278212308428304082401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G001082E0AtanP3 : Rat := ((476847356558606994902427852605406335654324200486683882538283601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G001082E0AtanP4 : Rat := ((372539653171019232101722983647269058664500568905858636924362090653170017362597924801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G001082E0AtanP5 : Rat := ((291048678944969282540137316233305937595423290969955534374605498785291551165795031139922676732479811006001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G001082E0AtanP6 : Rat := ((227383401456931273436698173745212501830764281712617357172992285899964535657335114239193732570398644717426229392987399105527201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G001082E0AtanH6_exact : hsum (-q11EdgeS005G001082E0AtanDown ^ 2) 6 0 = q11EdgeS005G001082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge8 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (-781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082E0AtanH5_exact : hsum (-q11EdgeS005G001082E0AtanDown ^ 2) 5 1 = q11EdgeS005G001082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge8 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (-781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-781255569622167321201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH6)) = q11EdgeS005G001082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E0AtanDown ^ 2) 5 0 q11EdgeS005G001082E0AtanH6 q11EdgeS005G001082E0AtanH5 q11EdgeS005G001082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_db9262f3f83d8581 : q11EdgeS005G001082E0AtanH4 = N3.frac (13291152715634321415877127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanH4_exact : hsum (-q11EdgeS005G001082E0AtanDown ^ 2) 4 2 = q11EdgeS005G001082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge8 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (-781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E0AtanH4 = N3.frac (13291152715634321415877127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db9262f3f83d8581
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-781255569622167321201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-781255569622167321201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH5) = N3.frac (-781255569622167321201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-781255569622167321201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291152715634321415877127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH5)) = N3.frac (13291152715634321415877127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291152715634321415877127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291152715634321415877127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH5)) = q11EdgeS005G001082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E0AtanDown ^ 2) 4 1 q11EdgeS005G001082E0AtanH5 q11EdgeS005G001082E0AtanH4 q11EdgeS005G001082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_62dc58869a1822a9 : q11EdgeS005G001082E0AtanH3 = N3.frac (16068441731795430238575961269958338357989979474215) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanH3_exact : hsum (-q11EdgeS005G001082E0AtanDown ^ 2) 3 3 = q11EdgeS005G001082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge8 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (-781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E0AtanH3 = N3.frac (16068441731795430238575961269958338357989979474215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62dc58869a1822a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E0AtanH4 = N3.frac (13291152715634321415877127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db9262f3f83d8581
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-781255569622167321201 : Int) * (13291152715634321415877127 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1153754120643123094938841417253551175039785503 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH4) = N3.frac (-1153754120643123094938841417253551175039785503) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1153754120643123094938841417253551175039785503 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068441731795430238575961269958338357989979474215 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH4)) = N3.frac (16068441731795430238575961269958338357989979474215) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068441731795430238575961269958338357989979474215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068441731795430238575961269958338357989979474215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH4)) = q11EdgeS005G001082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E0AtanDown ^ 2) 3 2 q11EdgeS005G001082E0AtanH4 q11EdgeS005G001082E0AtanH3 q11EdgeS005G001082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_066b2e60f78c208a : q11EdgeS005G001082E0AtanH2 = N3.frac (135984456189945021159959987614647969006734012597005210019675635894520061677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanH2_exact : hsum (-q11EdgeS005G001082E0AtanDown ^ 2) 2 4 = q11EdgeS005G001082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge8 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (-781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E0AtanH2 = N3.frac (135984456189945021159959987614647969006734012597005210019675635894520061677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_066b2e60f78c208a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E0AtanH3 = N3.frac (16068441731795430238575961269958338357989979474215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62dc58869a1822a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-781255569622167321201 : Int) * (16068441731795430238575961269958338357989979474215 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-12553559598114443590783988511351342396449492483489951137608321002332215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH3) = N3.frac (-12553559598114443590783988511351342396449492483489951137608321002332215) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-12553559598114443590783988511351342396449492483489951137608321002332215 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135984456189945021159959987614647969006734012597005210019675635894520061677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH3)) = N3.frac (135984456189945021159959987614647969006734012597005210019675635894520061677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135984456189945021159959987614647969006734012597005210019675635894520061677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135984456189945021159959987614647969006734012597005210019675635894520061677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH3)) = q11EdgeS005G001082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E0AtanDown ^ 2) 2 3 q11EdgeS005G001082E0AtanH3 q11EdgeS005G001082E0AtanH2 q11EdgeS005G001082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c1dfa908f5b67729 : q11EdgeS005G001082E0AtanH1 = N3.frac (822036292988209073258830213624914541165114438075545272090419122879187018156582213206694006301439529) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanH1_exact : hsum (-q11EdgeS005G001082E0AtanDown ^ 2) 1 5 = q11EdgeS005G001082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge8 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (-781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E0AtanH1 = N3.frac (822036292988209073258830213624914541165114438075545272090419122879187018156582213206694006301439529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1dfa908f5b67729
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E0AtanH2 = N3.frac (135984456189945021159959987614647969006734012597005210019675635894520061677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_066b2e60f78c208a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-781255569622167321201 : Int) * (135984456189945021159959987614647969006734012597005210019675635894520061677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-106238613780436154417714416787674318975601010588681446397298710789192089654799517382132389714077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH2) = N3.frac (-106238613780436154417714416787674318975601010588681446397298710789192089654799517382132389714077) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-106238613780436154417714416787674318975601010588681446397298710789192089654799517382132389714077 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822036292988209073258830213624914541165114438075545272090419122879187018156582213206694006301439529 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH2)) = N3.frac (822036292988209073258830213624914541165114438075545272090419122879187018156582213206694006301439529) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822036292988209073258830213624914541165114438075545272090419122879187018156582213206694006301439529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822036292988209073258830213624914541165114438075545272090419122879187018156582213206694006301439529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH2)) = q11EdgeS005G001082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E0AtanDown ^ 2) 1 4 q11EdgeS005G001082E0AtanH2 q11EdgeS005G001082E0AtanH1 q11EdgeS005G001082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_613dd4d42e9b9327 : q11EdgeS005G001082E0AtanH0 = N3.frac (993952129586016940981476126387356940510348656554205026880503075397850215507395052663907710764433580643232769127351777898317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanH0_exact : hsum (-q11EdgeS005G001082E0AtanDown ^ 2) 0 6 = q11EdgeS005G001082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge8 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (-781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E0AtanH0 = N3.frac (993952129586016940981476126387356940510348656554205026880503075397850215507395052663907710764433580643232769127351777898317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_613dd4d42e9b9327
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E0AtanH1 = N3.frac (822036292988209073258830213624914541165114438075545272090419122879187018156582213206694006301439529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1dfa908f5b67729
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-781255569622167321201 : Int) * (822036292988209073258830213624914541165114438075545272090419122879187018156582213206694006301439529 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-214073477442866036052754833802631106588073685046025559300776870299118969088807268505750248419484459589952082156007051443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH1) = N3.frac (-214073477442866036052754833802631106588073685046025559300776870299118969088807268505750248419484459589952082156007051443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-214073477442866036052754833802631106588073685046025559300776870299118969088807268505750248419484459589952082156007051443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993952129586016940981476126387356940510348656554205026880503075397850215507395052663907710764433580643232769127351777898317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH1)) = N3.frac (993952129586016940981476126387356940510348656554205026880503075397850215507395052663907710764433580643232769127351777898317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993952129586016940981476126387356940510348656554205026880503075397850215507395052663907710764433580643232769127351777898317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993952129586016940981476126387356940510348656554205026880503075397850215507395052663907710764433580643232769127351777898317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082E0AtanDown ^ 2)) * q11EdgeS005G001082E0AtanH1)) = q11EdgeS005G001082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E0AtanDown ^ 2) 0 5 q11EdgeS005G001082E0AtanH1 q11EdgeS005G001082E0AtanH0 q11EdgeS005G001082E0AtanH1_exact hBridge33
theorem q11EdgeS005G001082E0AtanP0_exact : (q11EdgeS005G001082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G001082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_47098066617c3f07 : q11EdgeS005G001082E0AtanP1 = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanP1_exact : (q11EdgeS005G001082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G001082E0AtanP1 = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47098066617c3f07
  have hBridge2 : q11EdgeS005G001082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge10 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (781255569622167321201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E0AtanP0 * (q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (781255569622167321201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (781255569622167321201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E0AtanP0 * (q11EdgeS005G001082E0AtanDown ^ 2)) = q11EdgeS005G001082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0AtanDown ^ 2) 0 q11EdgeS005G001082E0AtanP0 q11EdgeS005G001082E0AtanP1 q11EdgeS005G001082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_caf6472cf996897a : q11EdgeS005G001082E0AtanP2 = N3.frac (610360265065657130463278212308428304082401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanP2_exact : (q11EdgeS005G001082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G001082E0AtanP2 = N3.frac (610360265065657130463278212308428304082401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_caf6472cf996897a
  have hBridge2 : q11EdgeS005G001082E0AtanP1 = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47098066617c3f07
  have hBridge3 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge10 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (781255569622167321201 : Int) * (781255569622167321201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (610360265065657130463278212308428304082401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E0AtanP1 * (q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (610360265065657130463278212308428304082401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (610360265065657130463278212308428304082401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (610360265065657130463278212308428304082401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E0AtanP1 * (q11EdgeS005G001082E0AtanDown ^ 2)) = q11EdgeS005G001082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0AtanDown ^ 2) 1 q11EdgeS005G001082E0AtanP1 q11EdgeS005G001082E0AtanP2 q11EdgeS005G001082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b25a347a78b35cd7 : q11EdgeS005G001082E0AtanP3 = N3.frac (476847356558606994902427852605406335654324200486683882538283601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanP3_exact : (q11EdgeS005G001082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G001082E0AtanP3 = N3.frac (476847356558606994902427852605406335654324200486683882538283601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b25a347a78b35cd7
  have hBridge2 : q11EdgeS005G001082E0AtanP2 = N3.frac (610360265065657130463278212308428304082401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_caf6472cf996897a
  have hBridge3 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge10 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (610360265065657130463278212308428304082401 : Int) * (781255569622167321201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (476847356558606994902427852605406335654324200486683882538283601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E0AtanP2 * (q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (476847356558606994902427852605406335654324200486683882538283601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476847356558606994902427852605406335654324200486683882538283601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (476847356558606994902427852605406335654324200486683882538283601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E0AtanP2 * (q11EdgeS005G001082E0AtanDown ^ 2)) = q11EdgeS005G001082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0AtanDown ^ 2) 2 q11EdgeS005G001082E0AtanP2 q11EdgeS005G001082E0AtanP3 q11EdgeS005G001082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8b2aa26251cab482 : q11EdgeS005G001082E0AtanP4 = N3.frac (372539653171019232101722983647269058664500568905858636924362090653170017362597924801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanP4_exact : (q11EdgeS005G001082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G001082E0AtanP4 = N3.frac (372539653171019232101722983647269058664500568905858636924362090653170017362597924801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b2aa26251cab482
  have hBridge2 : q11EdgeS005G001082E0AtanP3 = N3.frac (476847356558606994902427852605406335654324200486683882538283601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b25a347a78b35cd7
  have hBridge3 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge10 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476847356558606994902427852605406335654324200486683882538283601 : Int) * (781255569622167321201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (372539653171019232101722983647269058664500568905858636924362090653170017362597924801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E0AtanP3 * (q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (372539653171019232101722983647269058664500568905858636924362090653170017362597924801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372539653171019232101722983647269058664500568905858636924362090653170017362597924801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (372539653171019232101722983647269058664500568905858636924362090653170017362597924801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E0AtanP3 * (q11EdgeS005G001082E0AtanDown ^ 2)) = q11EdgeS005G001082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0AtanDown ^ 2) 3 q11EdgeS005G001082E0AtanP3 q11EdgeS005G001082E0AtanP4 q11EdgeS005G001082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e69093889d9851db : q11EdgeS005G001082E0AtanP5 = N3.frac (291048678944969282540137316233305937595423290969955534374605498785291551165795031139922676732479811006001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanP5_exact : (q11EdgeS005G001082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G001082E0AtanP5 = N3.frac (291048678944969282540137316233305937595423290969955534374605498785291551165795031139922676732479811006001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e69093889d9851db
  have hBridge2 : q11EdgeS005G001082E0AtanP4 = N3.frac (372539653171019232101722983647269058664500568905858636924362090653170017362597924801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b2aa26251cab482
  have hBridge3 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge10 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (372539653171019232101722983647269058664500568905858636924362090653170017362597924801 : Int) * (781255569622167321201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (291048678944969282540137316233305937595423290969955534374605498785291551165795031139922676732479811006001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E0AtanP4 * (q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (291048678944969282540137316233305937595423290969955534374605498785291551165795031139922676732479811006001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291048678944969282540137316233305937595423290969955534374605498785291551165795031139922676732479811006001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (291048678944969282540137316233305937595423290969955534374605498785291551165795031139922676732479811006001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E0AtanP4 * (q11EdgeS005G001082E0AtanDown ^ 2)) = q11EdgeS005G001082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0AtanDown ^ 2) 4 q11EdgeS005G001082E0AtanP4 q11EdgeS005G001082E0AtanP5 q11EdgeS005G001082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1253c0f00efd4516 : q11EdgeS005G001082E0AtanP6 = N3.frac (227383401456931273436698173745212501830764281712617357172992285899964535657335114239193732570398644717426229392987399105527201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanP6_exact : (q11EdgeS005G001082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G001082E0AtanP6 = N3.frac (227383401456931273436698173745212501830764281712617357172992285899964535657335114239193732570398644717426229392987399105527201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1253c0f00efd4516
  have hBridge2 : q11EdgeS005G001082E0AtanP5 = N3.frac (291048678944969282540137316233305937595423290969955534374605498785291551165795031139922676732479811006001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e69093889d9851db
  have hBridge3 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27950949351 : Int) * (-27950949351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (781255569622167321201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E0AtanDown ^ 2) = (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanDown) := pow_two q11EdgeS005G001082E0AtanDown
  have hBridge10 : (q11EdgeS005G001082E0AtanDown ^ 2) = N3.frac (781255569622167321201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291048678944969282540137316233305937595423290969955534374605498785291551165795031139922676732479811006001 : Int) * (781255569622167321201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (227383401456931273436698173745212501830764281712617357172992285899964535657335114239193732570398644717426229392987399105527201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E0AtanP5 * (q11EdgeS005G001082E0AtanDown ^ 2)) = N3.frac (227383401456931273436698173745212501830764281712617357172992285899964535657335114239193732570398644717426229392987399105527201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227383401456931273436698173745212501830764281712617357172992285899964535657335114239193732570398644717426229392987399105527201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (227383401456931273436698173745212501830764281712617357172992285899964535657335114239193732570398644717426229392987399105527201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E0AtanP5 * (q11EdgeS005G001082E0AtanDown ^ 2)) = q11EdgeS005G001082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E0AtanDown ^ 2) 5 q11EdgeS005G001082E0AtanP5 q11EdgeS005G001082E0AtanP6 q11EdgeS005G001082E0AtanP5_exact hBridge19
def q11EdgeS005G001082E0AtanSeries : QI := ⟨((-33586263035869142398384257493534688845211964387163078392338465700522575958373615373483332696270327157544539565625409095813892976321743639934600174745932900387 : Rat) / (385 * 2 ^ 520)), ((-33586263034667269206136154477392527378170660481261367560073925718744698011090996975207431582876479031119341522346035288756044913543260041176962154559632463837 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS005G001082E0AtanShifted : QI := ⟨((77894538055108283661878609449377747068305477761967979513813613075935973438848852946928626432089895645053813280317974334108197263773589980576256424044870180757487297170476877 : Rat) / (36716461181640625 * 2 ^ 520)), ((77894538055222903221507055700838518994915978079515289296470178387087045391534309472175162513041385753206087485917444835902151884394445661416728073489092239099841165697511603 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G001082E0AtanPositive : QI := ⟨((120065914752131771393646522315105057560036439133578100087186080815243015755343482430462495159607224088560381112354803834270747393039161991635440917781120958707722250816556877 : Rat) / (36716461181640625 * 2 ^ 520)), ((120065914752246390953905096258585836796624478467764722706644349720257377680004472544067536996366614048527684810727010886316247700354572986145186889110425955212841860904546483 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G001082E0AtanValue : QI := ⟨((1047516805255 : Rat) / 1099511627776), ((1047516805257 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d63b10be19352514 : q11EdgeS005G001082E0AtanSeries.lo = N3.frac (-33586263035869142398384257493534688845211964387163078392338465700522575958373615373483332696270327157544539565625409095813892976321743639934600174745932900387) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_514c83930df14567 : q11EdgeS005G001082E0AtanSeries.hi = N3.frac (-33586263034667269206136154477392527378170660481261367560073925718744698011090996975207431582876479031119341522346035288756044913543260041176962154559632463837) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanSeries_exact : atser q11EdgeS005G001082E0AtanRatio = q11EdgeS005G001082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082E0AtanRatio q11EdgeS005G001082E0AtanDown q11EdgeS005G001082E0AtanUp q11EdgeS005G001082E0AtanH0 q11EdgeS005G001082E0AtanP6 q11EdgeS005G001082E0AtanSeries
    q11EdgeS005G001082E0AtanDown_exact q11EdgeS005G001082E0AtanUp_exact q11EdgeS005G001082E0AtanH0_exact q11EdgeS005G001082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E0AtanDown = N3.frac (-27950949351) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082E0AtanUp = N3.frac (-13975474675) (549755813888) := by simp only [q11EdgeS005G001082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082E0AtanH0 = N3.frac (993952129586016940981476126387356940510348656554205026880503075397850215507395052663907710764433580643232769127351777898317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_613dd4d42e9b9327
  have hBridge7 : q11EdgeS005G001082E0AtanP6 = N3.frac (227383401456931273436698173745212501830764281712617357172992285899964535657335114239193732570398644717426229392987399105527201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1253c0f00efd4516
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-27950949351 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-27950949351 : Int) * (993952129586016940981476126387356940510348656554205026880503075397850215507395052663907710764433580643232769127351777898317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-27781905631377348115201195437868688450963075390697478892406534989845045547931633882956862049315040504762573130782086012795659695142267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanH0) = N3.frac (-27781905631377348115201195437868688450963075390697478892406534989845045547931633882956862049315040504762573130782086012795659695142267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G001082E0AtanDown) = N3.frac (27950949351) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27950949351) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27950949351 : Int) * (227383401456931273436698173745212501830764281712617357172992285899964535657335114239193732570398644717426229392987399105527201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6355581937380785631717082359026632617403687211769263287985783928303620188854407269733502918151851560375824244842298266979813499303796551 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G001082E0AtanDown) * q11EdgeS005G001082E0AtanP6) = N3.frac (6355581937380785631717082359026632617403687211769263287985783928303620188854407269733502918151851560375824244842298266979813499303796551) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6355581937380785631717082359026632617403687211769263287985783928303620188854407269733502918151851560375824244842298266979813499303796551 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (488890918260060433209006335309740970569514400905327945229675686792586168373415943825654070627065504644294172680176789767677961484907427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G001082E0AtanDown) * q11EdgeS005G001082E0AtanP6) / (13 : Rat)) = N3.frac (488890918260060433209006335309740970569514400905327945229675686792586168373415943825654070627065504644294172680176789767677961484907427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-27781905631377348115201195437868688450963075390697478892406534989845045547931633882956862049315040504762573130782086012795659695142267 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (488890918260060433209006335309740970569514400905327945229675686792586168373415943825654070627065504644294172680176789767677961484907427 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-33586263035869142398384257493534688845211964387163078392338465700522575958373615373483332696270327157544539565625409095813892976321743639934600174745932900387 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanH0) - (((-q11EdgeS005G001082E0AtanDown) * q11EdgeS005G001082E0AtanP6) / (13 : Rat))) = N3.frac (-33586263035869142398384257493534688845211964387163078392338465700522575958373615373483332696270327157544539565625409095813892976321743639934600174745932900387) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-27781905631377348115201195437868688450963075390697478892406534989845045547931633882956862049315040504762573130782086012795659695142267 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (488890918260060433209006335309740970569514400905327945229675686792586168373415943825654070627065504644294172680176789767677961484907427 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-33586263035869142398007811486474442311641029508974577844999939611825473440546765094653041346622796880798785931242568657237786463358007511813488144402554181597 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanH0) + (((-q11EdgeS005G001082E0AtanDown) * q11EdgeS005G001082E0AtanP6) / (13 : Rat))) = N3.frac (-33586263035869142398007811486474442311641029508974577844999939611825473440546765094653041346622796880798785931242568657237786463358007511813488144402554181597) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-13975474675 : Int) * 1099511627776 - (-27950949351 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G001082E0AtanUp - q11EdgeS005G001082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-33586263035869142398007811486474442311641029508974577844999939611825473440546765094653041346622796880798785931242568657237786463358007511813488144402554181597 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-33586263034667269206136154477392527378170660481261367560073925718744698011090996975207431582876479031119341522346035288756044913543260041176962154559632463837 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanH0) + (((-q11EdgeS005G001082E0AtanDown) * q11EdgeS005G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G001082E0AtanUp - q11EdgeS005G001082E0AtanDown)) = N3.frac (-33586263034667269206136154477392527378170660481261367560073925718744698011090996975207431582876479031119341522346035288756044913543260041176962154559632463837) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G001082E0AtanSeries.lo = N3.frac (-33586263035869142398384257493534688845211964387163078392338465700522575958373615373483332696270327157544539565625409095813892976321743639934600174745932900387) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d63b10be19352514
  have hBridge53 : q11EdgeS005G001082E0AtanSeries.hi = N3.frac (-33586263034667269206136154477392527378170660481261367560073925718744698011090996975207431582876479031119341522346035288756044913543260041176962154559632463837) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_514c83930df14567
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-33586263035869142398384257493534688845211964387163078392338465700522575958373615373483332696270327157544539565625409095813892976321743639934600174745932900387 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-33586263035869142398384257493534688845211964387163078392338465700522575958373615373483332696270327157544539565625409095813892976321743639934600174745932900387 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanH0) - (((-q11EdgeS005G001082E0AtanDown) * q11EdgeS005G001082E0AtanP6) / (13 : Rat))) = q11EdgeS005G001082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-33586263034667269206136154477392527378170660481261367560073925718744698011090996975207431582876479031119341522346035288756044913543260041176962154559632463837 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-33586263034667269206136154477392527378170660481261367560073925718744698011090996975207431582876479031119341522346035288756044913543260041176962154559632463837 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G001082E0AtanDown * q11EdgeS005G001082E0AtanH0) + (((-q11EdgeS005G001082E0AtanDown) * q11EdgeS005G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G001082E0AtanUp - q11EdgeS005G001082E0AtanDown)) = q11EdgeS005G001082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_292f14653e112f91 : q11EdgeS005G001082E0AtanShifted.lo = N3.frac (77894538055108283661878609449377747068305477761967979513813613075935973438848852946928626432089895645053813280317974334108197263773589980576256424044870180757487297170476877) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf8599f1d0c2de0b : q11EdgeS005G001082E0AtanShifted.hi = N3.frac (77894538055222903221507055700838518994915978079515289296470178387087045391534309472175162513041385753206087485917444835902151884394445661416728073489092239099841165697511603) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanShifted_exact : atanS q11EdgeS005G001082E0AtanReduced = q11EdgeS005G001082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082E0AtanReduced q11EdgeS005G001082E0AtanRatio q11EdgeS005G001082E0AtanIndex q11EdgeS005G001082E0AtanSeries q11EdgeS005G001082E0AtanShifted
    q11EdgeS005G001082E0AtanIndex_exact q11EdgeS005G001082E0AtanRatio_exact q11EdgeS005G001082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082E0AtanSeries.lo = N3.frac (-33586263035869142398384257493534688845211964387163078392338465700522575958373615373483332696270327157544539565625409095813892976321743639934600174745932900387) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d63b10be19352514
  have hBridge9 : q11EdgeS005G001082E0AtanSeries.hi = N3.frac (-33586263034667269206136154477392527378170660481261367560073925718744698011090996975207431582876479031119341522346035288756044913543260041176962154559632463837) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_514c83930df14567
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-33586263035869142398384257493534688845211964387163078392338465700522575958373615373483332696270327157544539565625409095813892976321743639934600174745932900387 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (77894538055108283661878609449377747068305477761967979513813613075935973438848852946928626432089895645053813280317974334108197263773589980576256424044870180757487297170476877 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G001082E0AtanSeries.lo) = N3.frac (77894538055108283661878609449377747068305477761967979513813613075935973438848852946928626432089895645053813280317974334108197263773589980576256424044870180757487297170476877) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-33586263034667269206136154477392527378170660481261367560073925718744698011090996975207431582876479031119341522346035288756044913543260041176962154559632463837 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (77894538055222903221507055700838518994915978079515289296470178387087045391534309472175162513041385753206087485917444835902151884394445661416728073489092239099841165697511603 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G001082E0AtanSeries.hi) = N3.frac (77894538055222903221507055700838518994915978079515289296470178387087045391534309472175162513041385753206087485917444835902151884394445661416728073489092239099841165697511603) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082E0AtanShifted.lo = N3.frac (77894538055108283661878609449377747068305477761967979513813613075935973438848852946928626432089895645053813280317974334108197263773589980576256424044870180757487297170476877) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_292f14653e112f91
  have hBridge21 : q11EdgeS005G001082E0AtanShifted.hi = N3.frac (77894538055222903221507055700838518994915978079515289296470178387087045391534309472175162513041385753206087485917444835902151884394445661416728073489092239099841165697511603) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf8599f1d0c2de0b
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (77894538055108283661878609449377747068305477761967979513813613075935973438848852946928626432089895645053813280317974334108197263773589980576256424044870180757487297170476877 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (77894538055108283661878609449377747068305477761967979513813613075935973438848852946928626432089895645053813280317974334108197263773589980576256424044870180757487297170476877 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G001082E0AtanSeries.lo) = q11EdgeS005G001082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (77894538055222903221507055700838518994915978079515289296470178387087045391534309472175162513041385753206087485917444835902151884394445661416728073489092239099841165697511603 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (77894538055222903221507055700838518994915978079515289296470178387087045391534309472175162513041385753206087485917444835902151884394445661416728073489092239099841165697511603 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G001082E0AtanSeries.hi) = q11EdgeS005G001082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8c7e4a1931627733 : q11EdgeS005G001082E0AtanPositive.lo = N3.frac (120065914752131771393646522315105057560036439133578100087186080815243015755343482430462495159607224088560381112354803834270747393039161991635440917781120958707722250816556877) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f8359bc2ebba5bc : q11EdgeS005G001082E0AtanPositive.hi = N3.frac (120065914752246390953905096258585836796624478467764722706644349720257377680004472544067536996366614048527684810727010886316247700354572986145186889110425955212841860904546483) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E0AtanPositive_exact : atanP q11EdgeS005G001082E0AtanMagnitude = q11EdgeS005G001082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082E0AtanMagnitude q11EdgeS005G001082E0AtanReduced q11EdgeS005G001082E0AtanShifted q11EdgeS005G001082E0AtanPositive
    q11EdgeS005G001082E0AtanReduced_exact q11EdgeS005G001082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E0AtanMagnitude = N3.frac (11639648491136844135241) (8276051446850000000000) := by simp only [q11EdgeS005G001082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8276051446850000000000 < (11639648491136844135241 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G001082E0AtanShifted.lo = N3.frac (77894538055108283661878609449377747068305477761967979513813613075935973438848852946928626432089895645053813280317974334108197263773589980576256424044870180757487297170476877) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_292f14653e112f91
  have hBridge24 : q11EdgeS005G001082E0AtanShifted.hi = N3.frac (77894538055222903221507055700838518994915978079515289296470178387087045391534309472175162513041385753206087485917444835902151884394445661416728073489092239099841165697511603) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf8599f1d0c2de0b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (77894538055222903221507055700838518994915978079515289296470178387087045391534309472175162513041385753206087485917444835902151884394445661416728073489092239099841165697511603 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (120065914752131771393646522315105057560036439133578100087186080815243015755343482430462495159607224088560381112354803834270747393039161991635440917781120958707722250816556877 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082E0AtanShifted.hi) = N3.frac (120065914752131771393646522315105057560036439133578100087186080815243015755343482430462495159607224088560381112354803834270747393039161991635440917781120958707722250816556877) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (77894538055108283661878609449377747068305477761967979513813613075935973438848852946928626432089895645053813280317974334108197263773589980576256424044870180757487297170476877 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (120065914752246390953905096258585836796624478467764722706644349720257377680004472544067536996366614048527684810727010886316247700354572986145186889110425955212841860904546483 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082E0AtanShifted.lo) = N3.frac (120065914752246390953905096258585836796624478467764722706644349720257377680004472544067536996366614048527684810727010886316247700354572986145186889110425955212841860904546483) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G001082E0AtanPositive.lo = N3.frac (120065914752131771393646522315105057560036439133578100087186080815243015755343482430462495159607224088560381112354803834270747393039161991635440917781120958707722250816556877) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c7e4a1931627733
  have hBridge46 : q11EdgeS005G001082E0AtanPositive.hi = N3.frac (120065914752246390953905096258585836796624478467764722706644349720257377680004472544067536996366614048527684810727010886316247700354572986145186889110425955212841860904546483) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f8359bc2ebba5bc
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (120065914752131771393646522315105057560036439133578100087186080815243015755343482430462495159607224088560381112354803834270747393039161991635440917781120958707722250816556877 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (120065914752131771393646522315105057560036439133578100087186080815243015755343482430462495159607224088560381112354803834270747393039161991635440917781120958707722250816556877 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082E0AtanShifted.hi) = q11EdgeS005G001082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (120065914752246390953905096258585836796624478467764722706644349720257377680004472544067536996366614048527684810727010886316247700354572986145186889110425955212841860904546483 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (120065914752246390953905096258585836796624478467764722706644349720257377680004472544067536996366614048527684810727010886316247700354572986145186889110425955212841860904546483 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082E0AtanShifted.lo) = q11EdgeS005G001082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G001082E0AtanValue_exact : atanI q11EdgeS005G001082E0AtanArgument = q11EdgeS005G001082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082E0AtanArgument q11EdgeS005G001082E0AtanMagnitude q11EdgeS005G001082E0AtanPositive q11EdgeS005G001082E0AtanValue
    q11EdgeS005G001082E0AtanMagnitude_exact q11EdgeS005G001082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E0AtanArgument = N3.frac (11639648491136844135241) (8276051446850000000000) := by simp only [q11EdgeS005G001082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (11639648491136844135241 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082E0AtanPositive.lo = N3.frac (120065914752131771393646522315105057560036439133578100087186080815243015755343482430462495159607224088560381112354803834270747393039161991635440917781120958707722250816556877) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c7e4a1931627733
  have hBridge10 : q11EdgeS005G001082E0AtanPositive.hi = N3.frac (120065914752246390953905096258585836796624478467764722706644349720257377680004472544067536996366614048527684810727010886316247700354572986145186889110425955212841860904546483) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f8359bc2ebba5bc
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1047516805255 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (120065914752131771393646522315105057560036439133578100087186080815243015755343482430462495159607224088560381112354803834270747393039161991635440917781120958707722250816556877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29932553190968511617215941279491920610096992589530136328091580288843684256753288878239305768041746917007272727661736966875728144215980902509138430298493416606997001957015552 rfl
  have hInt13 : (120065914752131771393646522315105057560036439133578100087186080815243015755343482430462495159607224088560381112354803834270747393039161991635440917781120958707722250816556877 : Int) * 1099511627776 < ((1047516805255 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 96092985213032950378291862048370646750243726183127858067015137382857466904826681484766592786505563133301864611249325766979136232800606730044009881892482583393002998042984447 rfl
  have hBridge14 : (rdn q11EdgeS005G001082E0AtanPositive.lo) = N3.frac (1047516805255) 1099511627776 := root129_rdn_cert (1047516805255 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1047516805257 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (120065914752246390953905096258585836796624478467764722706644349720257377680004472544067536996366614048527684810727010886316247700354572986145186889110425955212841860904546483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29932554061841005678719139741447097913604955101254396988451071059144049872896032011131134949896002001668432701005067545696646991057185302498353356221571022030879282385911807 rfl
  have hInt17 : (120065914752246390953905096258585836796624478467764722706644349720257377680004472544067536996366614048527684810727010886316247700354572986145186889110425955212841860904546483 : Int) * 1099511627776 ≤ (1047516805257 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 96092984342160456316788663586415469446735763671403597406655646612557101288683938351874763604651308048640704637905995188158217385959402330054794955969404977969120717614088192 rfl
  have hBridge18 : (rup q11EdgeS005G001082E0AtanPositive.hi) = N3.frac (1047516805257) 1099511627776 := root129_rup_cert (1047516805257 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082E0AtanValue.lo = N3.frac (1047516805255) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082E0AtanValue.hi = N3.frac (1047516805257) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1047516805255 : Int) * 1099511627776 = (1047516805255 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082E0AtanPositive.lo) = q11EdgeS005G001082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1047516805257 : Int) * 1099511627776 = (1047516805257 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082E0AtanPositive.hi) = q11EdgeS005G001082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082E0 : EV := ⟨⟨((515543757005 : Rat) / 1099511627776), ((257771878505 : Rat) / 549755813888)⟩, ⟨((1383726473303 : Rat) / 2199023255552), ((1383726473305 : Rat) / 2199023255552)⟩, ⟨((1047516805255 : Rat) / 1099511627776), ((1047516805257 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082E0AtU_exact : edge q11EdgeS005G001082E0U q11EdgeS005G001082Y = q11EdgeS005G001082E0 := by
  refine q11Edge082_exact q11EdgeS005G001082E0U q11EdgeS005G001082Y q11EdgeS005G001082E0LogArgument q11EdgeS005G001082E0AtanArgument q11EdgeS005G001082E0LogValue q11EdgeS005G001082E0AtanValue q11EdgeS005G001082E0
    q11EdgeS005G001082E0LogArgument_exact q11EdgeS005G001082E0AtanArgument_exact q11EdgeS005G001082E0LogValue_exact q11EdgeS005G001082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E0U = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (11639648491136844135241 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082E0LogValue.lo = N3.frac (1383726473303) (1099511627776) := by simp only [q11EdgeS005G001082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082E0LogValue.hi = N3.frac (1383726473305) (1099511627776) := by simp only [q11EdgeS005G001082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1383726473303 : Int) * (2199023255552 : Int) = (1383726473303 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.lo) = N3.frac (1383726473303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1383726473305 : Int) * (2199023255552 : Int) = (1383726473305 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.hi) = N3.frac (1383726473305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082E0AtanValue.lo = N3.frac (1047516805255) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082E0AtanValue.hi = N3.frac (1047516805257) (1099511627776) := by simp only [q11EdgeS005G001082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1383726473303 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-815296782249 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.lo) - (1 : Rat)) = N3.frac (-815296782249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11639648491136844135241 : Int) * (-815296782249 : Int) * (16739391193479017258236604579840000 : Int) = (-9489767961333297019390634284137009 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.lo) - (1 : Rat))) = N3.frac (-9489767961333297019390634284137009) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (1047516805255 : Int) * (13077649369905482232997347328 : Int) = (13545785893328644426869921875 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082E0AtanValue.lo) = N3.frac (13545785893328644426869921875) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-9489767961333297019390634284137009 : Int) * 13077649369905482232997347328 + (13545785893328644426869921875 : Int) * 16739391193479017258236604579840000) * (16739391193479017258236604579840000 : Int) = (7848837982127367847002865715862991 : Int) * 16739391193479017258236604579840000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E0AtanValue.lo)) = N3.frac (7848837982127367847002865715862991) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1383726473305 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-815296782247 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.hi) - (1 : Rat)) = N3.frac (-815296782247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (11639648491136844135241 : Int) * (-815296782247 : Int) * (16739391193479017258236604579840000 : Int) = (-9489767961310017722408360595866527 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.hi) - (1 : Rat))) = N3.frac (-9489767961310017722408360595866527) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (1047516805257 : Int) * (13077649369905482232997347328 : Int) = (13545785893354507087641328125 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082E0AtanValue.hi) = N3.frac (13545785893354507087641328125) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-9489767961310017722408360595866527 : Int) * 13077649369905482232997347328 + (13545785893354507087641328125 : Int) * 16739391193479017258236604579840000) * (16739391193479017258236604579840000 : Int) = (7848837982183751349772539404133473 : Int) * 16739391193479017258236604579840000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E0AtanValue.hi)) = N3.frac (7848837982183751349772539404133473) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (16739391193479017258236604579840000 : Nat) := by decide +kernel
  have hInt79 : (515543757005 : Int) * 16739391193479017258236604579840000 ≤ (7848837982127367847002865715862991 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7848837982127367847002865715862991 : Int) * 1099511627776 < ((515543757005 : Int)+1) * 16739391193479017258236604579840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E0AtanValue.lo))) = N3.frac (515543757005) 1099511627776 := root129_rdn_cert (515543757005 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (16739391193479017258236604579840000 : Nat) := by decide +kernel
  have hInt83 : ((515543757010 : Int)-1) * 16739391193479017258236604579840000 < (7848837982183751349772539404133473 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (7848837982183751349772539404133473 : Int) * 1099511627776 ≤ (515543757010 : Int) * 16739391193479017258236604579840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E0AtanValue.hi))) = N3.frac (515543757010) 1099511627776 := root129_rup_cert (515543757010 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082E0.g.lo = N3.frac (515543757005) (1099511627776) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (515543757005 : Int) * 1099511627776 = (515543757005 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E0AtanValue.lo))) = q11EdgeS005G001082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082E0.g.hi = N3.frac (257771878505) (549755813888) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (515543757010 : Int) * 549755813888 = (257771878505 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E0AtanValue.hi))) = q11EdgeS005G001082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082E0.l.lo = N3.frac (1383726473303) (2199023255552) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1383726473303 : Int) * 2199023255552 = (1383726473303 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.lo) = q11EdgeS005G001082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082E0.l.hi = N3.frac (1383726473305) (2199023255552) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1383726473305 : Int) * 2199023255552 = (1383726473305 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E0LogValue.hi) = q11EdgeS005G001082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082E0.a.lo = N3.frac (1047516805255) (1099511627776) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1047516805255 : Int) * 1099511627776 = (1047516805255 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082E0AtanValue.lo = q11EdgeS005G001082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082E0.a.hi = N3.frac (1047516805257) (1099511627776) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1047516805257 : Int) * 1099511627776 = (1047516805257 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082E0AtanValue.hi = q11EdgeS005G001082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082E0_exact : edge (q11EdgeS005G001082X) q11EdgeS005G001082Y = q11EdgeS005G001082E0 := by
  rw [q11EdgeS005G001082E0U_exact]
  exact q11EdgeS005G001082E0AtU_exact

end Li2Lean.P0.Q11Data
end
