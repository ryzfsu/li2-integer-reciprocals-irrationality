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

def q11EdgeS005G001082P08U : Rat := ((2124406240278356578991 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082P08LogArgument : Rat := ((73006129424641600881707048992747572822578081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082P08AtanArgument : Rat := ((2124406240278356578991 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082P08U_exact : q11EdgeS005G001082X - pinnedEdge 8 = q11EdgeS005G001082P08U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 32 - (40 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (2124406240278356578991 : Int) * 7612193800686790045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X - pinnedEdge 8) = N3.frac (2124406240278356578991) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082P08U = N3.frac (2124406240278356578991) (7612193800686790045000) := by simp only [q11EdgeS005G001082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2124406240278356578991 : Int) * 7612193800686790045000 = (2124406240278356578991 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X - pinnedEdge 8) = q11EdgeS005G001082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082P08LogArgument_exact : q11EdgeS005G001082P08U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082P08LogArgument := by
  have hBridge1 : q11EdgeS005G001082P08U = N3.frac (2124406240278356578991) (7612193800686790045000) := by simp only [q11EdgeS005G001082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2124406240278356578991 : Int) * (2124406240278356578991 : Int) * (57945494459214397845373122565911102025000000 : Int) = (4513101873733622506784548992747572822578081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P08U * q11EdgeS005G001082P08U) = N3.frac (4513101873733622506784548992747572822578081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08U ^ 2) = (q11EdgeS005G001082P08U * q11EdgeS005G001082P08U) := pow_two q11EdgeS005G001082P08U
  have hBridge8 : (q11EdgeS005G001082P08U ^ 2) = N3.frac (4513101873733622506784548992747572822578081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4513101873733622506784548992747572822578081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (73006129424641600881707048992747572822578081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082P08U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (73006129424641600881707048992747572822578081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082P08LogArgument = N3.frac (73006129424641600881707048992747572822578081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73006129424641600881707048992747572822578081 : Int) * 57945494459214397845373122565911102025000000 = (73006129424641600881707048992747572822578081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082P08U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082P08AtanArgument_exact : q11EdgeS005G001082P08U / q11EdgeS005G001082Y = q11EdgeS005G001082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G001082P08U = N3.frac (2124406240278356578991) (7612193800686790045000) := by simp only [q11EdgeS005G001082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2124406240278356578991 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (2124406240278356578991 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P08U / q11EdgeS005G001082Y) = N3.frac (2124406240278356578991) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082P08AtanArgument = N3.frac (2124406240278356578991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2124406240278356578991 : Int) * 8276051446850000000000 = (2124406240278356578991 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P08U / q11EdgeS005G001082Y) = q11EdgeS005G001082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082P08LogK : Int := 0
def q11EdgeS005G001082P08LogDown : Rat := ((692643051461 : Rat) / 549755813888)
def q11EdgeS005G001082P08LogUp : Rat := ((1385286102923 : Rat) / 1099511627776)
def q11EdgeS005G001082P08LogY : Rat := ((142887237573 : Rat) / 1242398865349)
theorem q11EdgeS005G001082P08LogK_exact : logRed q11EdgeS005G001082P08LogArgument = q11EdgeS005G001082P08LogK := by
  have hBridge1 : q11EdgeS005G001082P08LogArgument = N3.frac (73006129424641600881707048992747572822578081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (564967009183198014288931047279243772956321 : Int) * 73006129424641600881707048992747572822578081 + (-711807794169618202018958017255676393183369 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082P08LogArgument.num = (73006129424641600881707048992747572822578081 : Int) ∧ q11EdgeS005G001082P08LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (564967009183198014288931047279243772956321) (-711807794169618202018958017255676393183369) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 73006129424641600881707048992747572822578081 := by decide +kernel
  have hInt6 : (73006129424641600881707048992747572822578081 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 73006129424641600881707048992747572822578081 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 57945494459214397845373122565911102025000000 := by decide +kernel
  have hInt9 : (57945494459214397845373122565911102025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 57945494459214397845373122565911102025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (73006129424641600881707048992747572822578081 : Int) * 1 * (57945494459214397845373122565911102025000000 : Int) = (73006129424641600881707048992747572822578081 : Int) * 57945494459214397845373122565911102025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P08LogArgument / pow2z (0 : Int)) = N3.frac (73006129424641600881707048992747572822578081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (73006129424641600881707048992747572822578081 : Int) * 3 ≤ (4 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 57945494459214397845373122565911102025000000 ≤ (73006129424641600881707048992747572822578081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 145 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 73006129424641600881707048992747572822578081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G001082P08LogDown_exact : rdn (q11EdgeS005G001082P08LogArgument / pow2z q11EdgeS005G001082P08LogK) = q11EdgeS005G001082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P08LogArgument = N3.frac (73006129424641600881707048992747572822578081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73006129424641600881707048992747572822578081 : Int) * 1 * (57945494459214397845373122565911102025000000 : Int) = (73006129424641600881707048992747572822578081 : Int) * 57945494459214397845373122565911102025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P08LogArgument / pow2z q11EdgeS005G001082P08LogK) = N3.frac (73006129424641600881707048992747572822578081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (57945494459214397845373122565911102025000000 : Nat) := by decide +kernel
  have hInt17 : (1385286102922 : Int) * 57945494459214397845373122565911102025000000 ≤ (73006129424641600881707048992747572822578081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (73006129424641600881707048992747572822578081 : Int) * 1099511627776 < ((1385286102922 : Int)+1) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082P08LogArgument / pow2z q11EdgeS005G001082P08LogK)) = N3.frac (1385286102922) 1099511627776 := root129_rdn_cert (1385286102922 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P08LogDown = N3.frac (692643051461) (549755813888) := by simp only [q11EdgeS005G001082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1385286102922 : Int) * 549755813888 = (692643051461 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082P08LogArgument / pow2z q11EdgeS005G001082P08LogK)) = q11EdgeS005G001082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P08LogUp_exact : rup (q11EdgeS005G001082P08LogArgument / pow2z q11EdgeS005G001082P08LogK) = q11EdgeS005G001082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P08LogArgument = N3.frac (73006129424641600881707048992747572822578081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73006129424641600881707048992747572822578081 : Int) * 1 * (57945494459214397845373122565911102025000000 : Int) = (73006129424641600881707048992747572822578081 : Int) * 57945494459214397845373122565911102025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P08LogArgument / pow2z q11EdgeS005G001082P08LogK) = N3.frac (73006129424641600881707048992747572822578081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (57945494459214397845373122565911102025000000 : Nat) := by decide +kernel
  have hInt17 : ((1385286102923 : Int)-1) * 57945494459214397845373122565911102025000000 < (73006129424641600881707048992747572822578081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (73006129424641600881707048992747572822578081 : Int) * 1099511627776 ≤ (1385286102923 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082P08LogArgument / pow2z q11EdgeS005G001082P08LogK)) = N3.frac (1385286102923) 1099511627776 := root129_rup_cert (1385286102923 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P08LogUp = N3.frac (1385286102923) (1099511627776) := by simp only [q11EdgeS005G001082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1385286102923 : Int) * 1099511627776 = (1385286102923 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082P08LogArgument / pow2z q11EdgeS005G001082P08LogK)) = q11EdgeS005G001082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P08LogY_exact : logCoordinate q11EdgeS005G001082P08LogDown = q11EdgeS005G001082P08LogY := by
  have hBridge1 : q11EdgeS005G001082P08LogDown = N3.frac (692643051461) (549755813888) := by simp only [q11EdgeS005G001082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((692643051461 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (142887237573 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082P08LogDown - (1 : Rat)) = N3.frac (142887237573) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((692643051461 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1242398865349 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P08LogDown + (1 : Rat)) = N3.frac (1242398865349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (142887237573 : Int) * 549755813888 * (1242398865349 : Int) = (142887237573 : Int) * 549755813888 * (1242398865349 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082P08LogDown - (1 : Rat)) / (q11EdgeS005G001082P08LogDown + (1 : Rat))) = N3.frac (142887237573) (1242398865349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082P08LogDown = ((q11EdgeS005G001082P08LogDown - (1 : Rat)) / (q11EdgeS005G001082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082P08LogDown = N3.frac (142887237573) (1242398865349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (142887237573 : Int) * 1242398865349 = (142887237573 : Int) * 1242398865349 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082P08LogDown = q11EdgeS005G001082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082P08LogH0 : Rat := ((3388418740177535717364507454406983515512435563911503645542863840954554342923924746628958295242652323146452757287266809075372 : Rat) / 3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385)
def q11EdgeS005G001082P08LogH1 : Rat := ((2203001590638553367325558989168237086615412098376520930792186951555760675632715352183920315226683009 : Rat) / 6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155)
def q11EdgeS005G001082P08LogH2 : Rat := ((285879617434163575846703372400945827134349719812067606408029527418946393952 : Rat) / 1415881822038354230957453651810414245218034756452939708517814692780172229385)
def q11EdgeS005G001082P08LogH3 : Rat := ((26480721467407796447617739236058341327226123108935 : Rat) / 183457262812970428340034171257695054591074522817277)
def q11EdgeS005G001082P08LogH4 : Rat := ((17162855210776495448182772 : Rat) / 152811939121427780656288299)
def q11EdgeS005G001082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P08LogP1 : Rat := ((20416762661242942930329 : Rat) / 1543554940620482632891801)
def q11EdgeS005G001082P08LogP2 : Rat := ((416844197565524017218449124558334841348048241 : Rat) / 2382561854713901666753690535814221488195773023601)
def q11EdgeS005G001082P08LogP3 : Rat := ((8510609048411567206491562179338226787211196816333401453253394001289 : Rat) / 3677615122177543457032347147559517520046843523254388853293025176052395401)
def q11EdgeS005G001082P08LogP4 : Rat := ((173759085044045619003094611874636875106144893714529717014266223775531967719266940063194081 : Rat) / 5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201)
def q11EdgeS005G001082P08LogP5 : Rat := ((3547597999579007675734900475886139857328914680077710352905235144949348489044343578342480038607735119477588182649 : Rat) / 8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001)
def q11EdgeS005G001082P08LogP6 : Rat := ((72430466374904841487023734403720291276723807855761165830728042289398479511956113329765716104129040494448948457134681465723249733661521 : Rat) / 13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801)
theorem q11EdgeS005G001082P08LogH6_exact : hsum (q11EdgeS005G001082P08LogY ^ 2) 6 0 = q11EdgeS005G001082P08LogH6 := by
  have hBridge1 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge8 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082P08LogH5_exact : hsum (q11EdgeS005G001082P08LogY ^ 2) 5 1 = q11EdgeS005G001082P08LogH5 := by
  have hBridge1 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge8 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20416762661242942930329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1543554940620482632891801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH6)) = q11EdgeS005G001082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 5 0 q11EdgeS005G001082P08LogH6 q11EdgeS005G001082P08LogH5 q11EdgeS005G001082P08LogH6_exact hBridge32
theorem q11EdgeS005G001082P08LogH4_exact : hsum (q11EdgeS005G001082P08LogY ^ 2) 4 2 = q11EdgeS005G001082P08LogH4 := by
  have hBridge1 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge8 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P08LogH4 = N3.frac (17162855210776495448182772) (152811939121427780656288299) := by simp only [q11EdgeS005G001082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16979104346825308961809811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20416762661242942930329 : Int) * (1 : Int) * (16979104346825308961809811 : Int) = (20416762661242942930329 : Int) * 1543554940620482632891801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH5) = N3.frac (20416762661242942930329) (16979104346825308961809811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16979104346825308961809811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (152811939121427780656288299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16979104346825308961809811 + (20416762661242942930329 : Int) * 9) * (152811939121427780656288299 : Int) = (17162855210776495448182772 : Int) * 9 * 16979104346825308961809811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH5)) = N3.frac (17162855210776495448182772) (152811939121427780656288299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152811939121427780656288299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (152811939121427780656288299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17162855210776495448182772 : Int) * 152811939121427780656288299 = (17162855210776495448182772 : Int) * 152811939121427780656288299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH5)) = q11EdgeS005G001082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 4 1 q11EdgeS005G001082P08LogH5 q11EdgeS005G001082P08LogH4 q11EdgeS005G001082P08LogH5_exact hBridge32
theorem q11EdgeS005G001082P08LogH3_exact : hsum (q11EdgeS005G001082P08LogY ^ 2) 3 3 = q11EdgeS005G001082P08LogH3 := by
  have hBridge1 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge8 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P08LogH3 = N3.frac (26480721467407796447617739236058341327226123108935) (183457262812970428340034171257695054591074522817277) := by simp only [q11EdgeS005G001082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P08LogH4 = N3.frac (17162855210776495448182772) (152811939121427780656288299) := by simp only [q11EdgeS005G001082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (152811939121427780656288299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26208180401852918334290595893956436370153503259611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20416762661242942930329 : Int) * (17162855210776495448182772 : Int) * (26208180401852918334290595893956436370153503259611 : Int) = (38934437936411159046734763157414993867517121332 : Int) * 1543554940620482632891801 * 152811939121427780656288299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH4) = N3.frac (38934437936411159046734763157414993867517121332) (26208180401852918334290595893956436370153503259611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26208180401852918334290595893956436370153503259611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (183457262812970428340034171257695054591074522817277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 26208180401852918334290595893956436370153503259611 + (38934437936411159046734763157414993867517121332 : Int) * 7) * (183457262812970428340034171257695054591074522817277 : Int) = (26480721467407796447617739236058341327226123108935 : Int) * 7 * 26208180401852918334290595893956436370153503259611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH4)) = N3.frac (26480721467407796447617739236058341327226123108935) (183457262812970428340034171257695054591074522817277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183457262812970428340034171257695054591074522817277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (183457262812970428340034171257695054591074522817277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26480721467407796447617739236058341327226123108935 : Int) * 183457262812970428340034171257695054591074522817277 = (26480721467407796447617739236058341327226123108935 : Int) * 183457262812970428340034171257695054591074522817277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH4)) = q11EdgeS005G001082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 3 2 q11EdgeS005G001082P08LogH4 q11EdgeS005G001082P08LogH3 q11EdgeS005G001082P08LogH4_exact hBridge32
theorem q11EdgeS005G001082P08LogH2_exact : hsum (q11EdgeS005G001082P08LogY ^ 2) 2 4 = q11EdgeS005G001082P08LogH2 := by
  have hBridge1 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge8 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P08LogH2 = N3.frac (285879617434163575846703372400945827134349719812067606408029527418946393952) (1415881822038354230957453651810414245218034756452939708517814692780172229385) := by simp only [q11EdgeS005G001082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P08LogH3 = N3.frac (26480721467407796447617739236058341327226123108935) (183457262812970428340034171257695054591074522817277) := by simp only [q11EdgeS005G001082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (183457262812970428340034171257695054591074522817277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (283176364407670846191490730362082849043606951290587941703562938556034445877 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20416762661242942930329 : Int) * (26480721467407796447617739236058341327226123108935 : Int) * (283176364407670846191490730362082849043606951290587941703562938556034445877 : Int) = (540650605298545931042528407772595618148553704295932940893317772582389615 : Int) * 1543554940620482632891801 * 183457262812970428340034171257695054591074522817277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH3) = N3.frac (540650605298545931042528407772595618148553704295932940893317772582389615) (283176364407670846191490730362082849043606951290587941703562938556034445877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (283176364407670846191490730362082849043606951290587941703562938556034445877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1415881822038354230957453651810414245218034756452939708517814692780172229385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 283176364407670846191490730362082849043606951290587941703562938556034445877 + (540650605298545931042528407772595618148553704295932940893317772582389615 : Int) * 5) * (1415881822038354230957453651810414245218034756452939708517814692780172229385 : Int) = (285879617434163575846703372400945827134349719812067606408029527418946393952 : Int) * 5 * 283176364407670846191490730362082849043606951290587941703562938556034445877 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH3)) = N3.frac (285879617434163575846703372400945827134349719812067606408029527418946393952) (1415881822038354230957453651810414245218034756452939708517814692780172229385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1415881822038354230957453651810414245218034756452939708517814692780172229385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1415881822038354230957453651810414245218034756452939708517814692780172229385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (285879617434163575846703372400945827134349719812067606408029527418946393952 : Int) * 1415881822038354230957453651810414245218034756452939708517814692780172229385 = (285879617434163575846703372400945827134349719812067606408029527418946393952 : Int) * 1415881822038354230957453651810414245218034756452939708517814692780172229385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH3)) = q11EdgeS005G001082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 2 3 q11EdgeS005G001082P08LogH3 q11EdgeS005G001082P08LogH2 q11EdgeS005G001082P08LogH3_exact hBridge32
theorem q11EdgeS005G001082P08LogH1_exact : hsum (q11EdgeS005G001082P08LogY ^ 2) 1 5 = q11EdgeS005G001082P08LogH1 := by
  have hBridge1 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge8 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P08LogH1 = N3.frac (2203001590638553367325558989168237086615412098376520930792186951555760675632715352183920315226683009) (6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155) := by simp only [q11EdgeS005G001082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P08LogH2 = N3.frac (285879617434163575846703372400945827134349719812067606408029527418946393952) (1415881822038354230957453651810414245218034756452939708517814692780172229385) := by simp only [q11EdgeS005G001082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1415881822038354230957453651810414245218034756452939708517814692780172229385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2185491381742032623466276977021447915068094445435990818455920575363351743178438235038162915657772385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20416762661242942930329 : Int) * (285879617434163575846703372400945827134349719812067606408029527418946393952 : Int) * (2185491381742032623466276977021447915068094445435990818455920575363351743178438235038162915657772385 : Int) = (5836736298840247953094004048929723849105884313510037445422125397469644151425705715252466522970208 : Int) * 1543554940620482632891801 * 1415881822038354230957453651810414245218034756452939708517814692780172229385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH2) = N3.frac (5836736298840247953094004048929723849105884313510037445422125397469644151425705715252466522970208) (2185491381742032623466276977021447915068094445435990818455920575363351743178438235038162915657772385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2185491381742032623466276977021447915068094445435990818455920575363351743178438235038162915657772385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2185491381742032623466276977021447915068094445435990818455920575363351743178438235038162915657772385 + (5836736298840247953094004048929723849105884313510037445422125397469644151425705715252466522970208 : Int) * 3) * (6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155 : Int) = (2203001590638553367325558989168237086615412098376520930792186951555760675632715352183920315226683009 : Int) * 3 * 2185491381742032623466276977021447915068094445435990818455920575363351743178438235038162915657772385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH2)) = N3.frac (2203001590638553367325558989168237086615412098376520930792186951555760675632715352183920315226683009) (6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2203001590638553367325558989168237086615412098376520930792186951555760675632715352183920315226683009 : Int) * 6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155 = (2203001590638553367325558989168237086615412098376520930792186951555760675632715352183920315226683009 : Int) * 6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH2)) = q11EdgeS005G001082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 1 4 q11EdgeS005G001082P08LogH2 q11EdgeS005G001082P08LogH1 q11EdgeS005G001082P08LogH2_exact hBridge32
theorem q11EdgeS005G001082P08LogH0_exact : hsum (q11EdgeS005G001082P08LogY ^ 2) 0 6 = q11EdgeS005G001082P08LogH0 := by
  have hBridge1 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge8 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P08LogH0 = N3.frac (3388418740177535717364507454406983515512435563911503645542863840954554342923924746628958295242652323146452757287266809075372) (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385) := by simp only [q11EdgeS005G001082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P08LogH1 = N3.frac (2203001590638553367325558989168237086615412098376520930792186951555760675632715352183920315226683009) (6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155) := by simp only [q11EdgeS005G001082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20416762661242942930329 : Int) * (2203001590638553367325558989168237086615412098376520930792186951555760675632715352183920315226683009 : Int) * (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 : Int) = (14992720206136009066339156150114162673257149095151591086238799507184642309019836472162988610106066086723510239032418359987 : Int) * 1543554940620482632891801 * 6556474145226097870398830931064343745204283336307972455367761726090055229535314705114488746973317155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH1) = N3.frac (14992720206136009066339156150114162673257149095151591086238799507184642309019836472162988610106066086723510239032418359987) (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 + (14992720206136009066339156150114162673257149095151591086238799507184642309019836472162988610106066086723510239032418359987 : Int) * 1) * (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 : Int) = (3388418740177535717364507454406983515512435563911503645542863840954554342923924746628958295242652323146452757287266809075372 : Int) * 1 * 3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH1)) = N3.frac (3388418740177535717364507454406983515512435563911503645542863840954554342923924746628958295242652323146452757287266809075372) (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3388418740177535717364507454406983515512435563911503645542863840954554342923924746628958295242652323146452757287266809075372 : Int) * 3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 = (3388418740177535717364507454406983515512435563911503645542863840954554342923924746628958295242652323146452757287266809075372 : Int) * 3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P08LogY ^ 2) * q11EdgeS005G001082P08LogH1)) = q11EdgeS005G001082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 0 5 q11EdgeS005G001082P08LogH1 q11EdgeS005G001082P08LogH0 q11EdgeS005G001082P08LogH1_exact hBridge32
theorem q11EdgeS005G001082P08LogP0_exact : (q11EdgeS005G001082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P08LogP0 := by
  have hBridge1 : q11EdgeS005G001082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082P08LogP1_exact : (q11EdgeS005G001082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P08LogP1 := by
  have hBridge1 : q11EdgeS005G001082P08LogP1 = N3.frac (20416762661242942930329) (1543554940620482632891801) := by simp only [q11EdgeS005G001082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge10 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (20416762661242942930329 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1 * 1543554940620482632891801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P08LogP0 * (q11EdgeS005G001082P08LogY ^ 2)) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20416762661242942930329 : Int) * 1543554940620482632891801 = (20416762661242942930329 : Int) * 1543554940620482632891801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P08LogP0 * (q11EdgeS005G001082P08LogY ^ 2)) = q11EdgeS005G001082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 0 q11EdgeS005G001082P08LogP0 q11EdgeS005G001082P08LogP1 q11EdgeS005G001082P08LogP0_exact hBridge19
theorem q11EdgeS005G001082P08LogP2_exact : (q11EdgeS005G001082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P08LogP2 := by
  have hBridge1 : q11EdgeS005G001082P08LogP2 = N3.frac (416844197565524017218449124558334841348048241) (2382561854713901666753690535814221488195773023601) := by simp only [q11EdgeS005G001082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P08LogP1 = N3.frac (20416762661242942930329) (1543554940620482632891801) := by simp only [q11EdgeS005G001082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge10 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge9.trans hBridge8
  have hInt11 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2382561854713901666753690535814221488195773023601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20416762661242942930329 : Int) * (20416762661242942930329 : Int) * (2382561854713901666753690535814221488195773023601 : Int) = (416844197565524017218449124558334841348048241 : Int) * 1543554940620482632891801 * 1543554940620482632891801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P08LogP1 * (q11EdgeS005G001082P08LogY ^ 2)) = N3.frac (416844197565524017218449124558334841348048241) (2382561854713901666753690535814221488195773023601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2382561854713901666753690535814221488195773023601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2382561854713901666753690535814221488195773023601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (416844197565524017218449124558334841348048241 : Int) * 2382561854713901666753690535814221488195773023601 = (416844197565524017218449124558334841348048241 : Int) * 2382561854713901666753690535814221488195773023601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P08LogP1 * (q11EdgeS005G001082P08LogY ^ 2)) = q11EdgeS005G001082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 1 q11EdgeS005G001082P08LogP1 q11EdgeS005G001082P08LogP2 q11EdgeS005G001082P08LogP1_exact hBridge19
theorem q11EdgeS005G001082P08LogP3_exact : (q11EdgeS005G001082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P08LogP3 := by
  have hBridge1 : q11EdgeS005G001082P08LogP3 = N3.frac (8510609048411567206491562179338226787211196816333401453253394001289) (3677615122177543457032347147559517520046843523254388853293025176052395401) := by simp only [q11EdgeS005G001082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P08LogP2 = N3.frac (416844197565524017218449124558334841348048241) (2382561854713901666753690535814221488195773023601) := by simp only [q11EdgeS005G001082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge10 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge9.trans hBridge8
  have hInt11 : (2382561854713901666753690535814221488195773023601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3677615122177543457032347147559517520046843523254388853293025176052395401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (416844197565524017218449124558334841348048241 : Int) * (20416762661242942930329 : Int) * (3677615122177543457032347147559517520046843523254388853293025176052395401 : Int) = (8510609048411567206491562179338226787211196816333401453253394001289 : Int) * 2382561854713901666753690535814221488195773023601 * 1543554940620482632891801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P08LogP2 * (q11EdgeS005G001082P08LogY ^ 2)) = N3.frac (8510609048411567206491562179338226787211196816333401453253394001289) (3677615122177543457032347147559517520046843523254388853293025176052395401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3677615122177543457032347147559517520046843523254388853293025176052395401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3677615122177543457032347147559517520046843523254388853293025176052395401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8510609048411567206491562179338226787211196816333401453253394001289 : Int) * 3677615122177543457032347147559517520046843523254388853293025176052395401 = (8510609048411567206491562179338226787211196816333401453253394001289 : Int) * 3677615122177543457032347147559517520046843523254388853293025176052395401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P08LogP2 * (q11EdgeS005G001082P08LogY ^ 2)) = q11EdgeS005G001082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 2 q11EdgeS005G001082P08LogP2 q11EdgeS005G001082P08LogP3 q11EdgeS005G001082P08LogP2_exact hBridge19
theorem q11EdgeS005G001082P08LogP4_exact : (q11EdgeS005G001082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P08LogP4 := by
  have hBridge1 : q11EdgeS005G001082P08LogP4 = N3.frac (173759085044045619003094611874636875106144893714529717014266223775531967719266940063194081) (5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201) := by simp only [q11EdgeS005G001082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P08LogP3 = N3.frac (8510609048411567206491562179338226787211196816333401453253394001289) (3677615122177543457032347147559517520046843523254388853293025176052395401) := by simp only [q11EdgeS005G001082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge10 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge9.trans hBridge8
  have hInt11 : (3677615122177543457032347147559517520046843523254388853293025176052395401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8510609048411567206491562179338226787211196816333401453253394001289 : Int) * (20416762661242942930329 : Int) * (5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201 : Int) = (173759085044045619003094611874636875106144893714529717014266223775531967719266940063194081 : Int) * 3677615122177543457032347147559517520046843523254388853293025176052395401 * 1543554940620482632891801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P08LogP3 * (q11EdgeS005G001082P08LogY ^ 2)) = N3.frac (173759085044045619003094611874636875106144893714529717014266223775531967719266940063194081) (5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173759085044045619003094611874636875106144893714529717014266223775531967719266940063194081 : Int) * 5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201 = (173759085044045619003094611874636875106144893714529717014266223775531967719266940063194081 : Int) * 5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P08LogP3 * (q11EdgeS005G001082P08LogY ^ 2)) = q11EdgeS005G001082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 3 q11EdgeS005G001082P08LogP3 q11EdgeS005G001082P08LogP4 q11EdgeS005G001082P08LogP3_exact hBridge19
theorem q11EdgeS005G001082P08LogP5_exact : (q11EdgeS005G001082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P08LogP5 := by
  have hBridge1 : q11EdgeS005G001082P08LogP5 = N3.frac (3547597999579007675734900475886139857328914680077710352905235144949348489044343578342480038607735119477588182649) (8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001) := by simp only [q11EdgeS005G001082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P08LogP4 = N3.frac (173759085044045619003094611874636875106144893714529717014266223775531967719266940063194081) (5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201) := by simp only [q11EdgeS005G001082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge10 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge9.trans hBridge8
  have hInt11 : (5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (173759085044045619003094611874636875106144893714529717014266223775531967719266940063194081 : Int) * (20416762661242942930329 : Int) * (8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001 : Int) = (3547597999579007675734900475886139857328914680077710352905235144949348489044343578342480038607735119477588182649 : Int) * 5676600991537747073938381758497267311865180377755820307677715780164549982281657753345877703007201 * 1543554940620482632891801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P08LogP4 * (q11EdgeS005G001082P08LogY ^ 2)) = N3.frac (3547597999579007675734900475886139857328914680077710352905235144949348489044343578342480038607735119477588182649) (8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3547597999579007675734900475886139857328914680077710352905235144949348489044343578342480038607735119477588182649 : Int) * 8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001 = (3547597999579007675734900475886139857328914680077710352905235144949348489044343578342480038607735119477588182649 : Int) * 8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P08LogP4 * (q11EdgeS005G001082P08LogY ^ 2)) = q11EdgeS005G001082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 4 q11EdgeS005G001082P08LogP4 q11EdgeS005G001082P08LogP5 q11EdgeS005G001082P08LogP4_exact hBridge19
theorem q11EdgeS005G001082P08LogP6_exact : (q11EdgeS005G001082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P08LogP6 := by
  have hBridge1 : q11EdgeS005G001082P08LogP6 = N3.frac (72430466374904841487023734403720291276723807855761165830728042289398479511956113329765716104129040494448948457134681465723249733661521) (13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801) := by simp only [q11EdgeS005G001082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P08LogP5 = N3.frac (3547597999579007675734900475886139857328914680077710352905235144949348489044343578342480038607735119477588182649) (8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001) := by simp only [q11EdgeS005G001082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge10 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge9.trans hBridge8
  have hInt11 : (8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3547597999579007675734900475886139857328914680077710352905235144949348489044343578342480038607735119477588182649 : Int) * (20416762661242942930329 : Int) * (13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801 : Int) = (72430466374904841487023734403720291276723807855761165830728042289398479511956113329765716104129040494448948457134681465723249733661521 : Int) * 8762145506419220021553683891576284033348515363159355985601623484278882339259493273134533263980639628726569472852556859001 * 1543554940620482632891801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P08LogP5 * (q11EdgeS005G001082P08LogY ^ 2)) = N3.frac (72430466374904841487023734403720291276723807855761165830728042289398479511956113329765716104129040494448948457134681465723249733661521) (13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72430466374904841487023734403720291276723807855761165830728042289398479511956113329765716104129040494448948457134681465723249733661521 : Int) * 13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801 = (72430466374904841487023734403720291276723807855761165830728042289398479511956113329765716104129040494448948457134681465723249733661521 : Int) * 13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P08LogP5 * (q11EdgeS005G001082P08LogY ^ 2)) = q11EdgeS005G001082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08LogY ^ 2) 5 q11EdgeS005G001082P08LogP5 q11EdgeS005G001082P08LogP6 q11EdgeS005G001082P08LogP5_exact hBridge19
def q11EdgeS005G001082P08LogPositive : QI := ⟨((63507952243 : Rat) / 274877906944), ((254031808977 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P08LogPositive_exact : logPos q11EdgeS005G001082P08LogArgument q11EdgeS005G001082P08LogK = q11EdgeS005G001082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082P08LogArgument q11EdgeS005G001082P08LogK q11EdgeS005G001082P08LogDown q11EdgeS005G001082P08LogUp q11EdgeS005G001082P08LogY q11EdgeS005G001082P08LogH0 q11EdgeS005G001082P08LogP6 q11EdgeS005G001082P08LogPositive
    q11EdgeS005G001082P08LogDown_exact q11EdgeS005G001082P08LogUp_exact q11EdgeS005G001082P08LogY_exact q11EdgeS005G001082P08LogH0_exact q11EdgeS005G001082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P08LogDown = N3.frac (692643051461) (549755813888) := by simp only [q11EdgeS005G001082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P08LogUp = N3.frac (1385286102923) (1099511627776) := by simp only [q11EdgeS005G001082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P08LogY = N3.frac (142887237573) (1242398865349) := by simp only [q11EdgeS005G001082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082P08LogH0 = N3.frac (3388418740177535717364507454406983515512435563911503645542863840954554342923924746628958295242652323146452757287266809075372) (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385) := by simp only [q11EdgeS005G001082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P08LogP6 = N3.frac (72430466374904841487023734403720291276723807855761165830728042289398479511956113329765716104129040494448948457134681465723249733661521) (13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801) := by simp only [q11EdgeS005G001082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (692643051461 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1242398865349 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1242398865349 ≤ (142887237573 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G001082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (142887237573 : Int) * (3388418740177535717364507454406983515512435563911503645542863840954554342923924746628958295242652323146452757287266809075372 : Int) * (4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365 : Int) = (484161793524552906244755358075980119411320111256477246548338768197264693493709746737145794813845938180067562002726599556190311427352156 : Int) * 1242398865349 * 3373426019971399708298168298256869352839178414816352054456625041447369700614904910156795306632546257059729247048234390715385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0) = N3.frac (484161793524552906244755358075980119411320111256477246548338768197264693493709746737145794813845938180067562002726599556190311427352156) (4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (484161793524552906244755358075980119411320111256477246548338768197264693493709746737145794813845938180067562002726599556190311427352156 : Int) * (4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365 : Int) = (968323587049105812489510716151960238822640222512954493096677536394529386987419493474291589627691876360135124005453199112380622854704312 : Int) * 1 * 4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0)) = N3.frac (968323587049105812489510716151960238822640222512954493096677536394529386987419493474291589627691876360135124005453199112380622854704312) (4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (16803262004898014453231570698906839358705219304382149261239549382075396154229173748023645235829840162149800134238560474000734130393875243841330947094277694549 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (142887237573 : Int) * (72430466374904841487023734403720291276723807855761165830728042289398479511956113329765716104129040494448948457134681465723249733661521 : Int) * (16803262004898014453231570698906839358705219304382149261239549382075396154229173748023645235829840162149800134238560474000734130393875243841330947094277694549 : Int) = (10349389256434216170824266934434034754697994218191349418802687682158471361289846259299945969401158215378864285914635037450477840963302726295528533 : Int) * 1242398865349 * 13524852986868947888820155905171890951301077824453802201843747187930607442756631744429016970346405813481570192301723067726267425201976430045950801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) = N3.frac (10349389256434216170824266934434034754697994218191349418802687682158471361289846259299945969401158215378864285914635037450477840963302726295528533) (16803262004898014453231570698906839358705219304382149261239549382075396154229173748023645235829840162149800134238560474000734130393875243841330947094277694549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1242398865349 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (142887237573 : Int) * (142887237573 : Int) * (1543554940620482632891801 : Int) = (20416762661242942930329 : Int) * 1242398865349 * 1242398865349 := by decide +kernel
  have hBridge36 : (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) = N3.frac (20416762661242942930329) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G001082P08LogY ^ 2) = (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogY) := pow_two q11EdgeS005G001082P08LogY
  have hBridge38 : (q11EdgeS005G001082P08LogY ^ 2) = N3.frac (20416762661242942930329) (1543554940620482632891801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1543554940620482632891801 - (20416762661242942930329 : Int) * 1) * (1543554940620482632891801 : Int) = (1523138177959239689961472 : Int) * 1 * 1543554940620482632891801 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2)) = N3.frac (1523138177959239689961472) (1543554940620482632891801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16803262004898014453231570698906839358705219304382149261239549382075396154229173748023645235829840162149800134238560474000734130393875243841330947094277694549 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1543554940620482632891801 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (16581003500674785137902302446768018653376483929555655050798166364183131438645790127172673967428283470306063305980179483135055139482183104080958777058266185728 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1523138177959239689961472 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (10349389256434216170824266934434034754697994218191349418802687682158471361289846259299945969401158215378864285914635037450477840963302726295528533 : Int) * 1543554940620482632891801 * (16581003500674785137902302446768018653376483929555655050798166364183131438645790127172673967428283470306063305980179483135055139482183104080958777058266185728 : Int) = (10349389256434216170824266934434034754697994218191349418802687682158471361289846259299945969401158215378864285914635037450477840963302726295528533 : Int) * 16803262004898014453231570698906839358705219304382149261239549382075396154229173748023645235829840162149800134238560474000734130393875243841330947094277694549 * (1523138177959239689961472 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2))) = N3.frac (10349389256434216170824266934434034754697994218191349418802687682158471361289846259299945969401158215378864285914635037450477840963302726295528533) (16581003500674785137902302446768018653376483929555655050798166364183131438645790127172673967428283470306063305980179483135055139482183104080958777058266185728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16581003500674785137902302446768018653376483929555655050798166364183131438645790127172673967428283470306063305980179483135055139482183104080958777058266185728 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8290501750337392568951151223384009326688241964777827525399083182091565719322895063586336983714141735153031652990089741567527569741091552040479388529133092864 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (10349389256434216170824266934434034754697994218191349418802687682158471361289846259299945969401158215378864285914635037450477840963302726295528533 : Int) * (8290501750337392568951151223384009326688241964777827525399083182091565719322895063586336983714141735153031652990089741567527569741091552040479388529133092864 : Int) = (10349389256434216170824266934434034754697994218191349418802687682158471361289846259299945969401158215378864285914635037450477840963302726295528533 : Int) * 1 * 16581003500674785137902302446768018653376483929555655050798166364183131438645790127172673967428283470306063305980179483135055139482183104080958777058266185728 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2)))) = N3.frac (10349389256434216170824266934434034754697994218191349418802687682158471361289846259299945969401158215378864285914635037450477840963302726295528533) (8290501750337392568951151223384009326688241964777827525399083182091565719322895063586336983714141735153031652990089741567527569741091552040479388529133092864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G001082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G001082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G001082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G001082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1385286102923 : Int) * 549755813888 - (692643051461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G001082P08LogUp - q11EdgeS005G001082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1385286102922 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (692643051461 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1385286102922 : Int) = (1 : Int) * 1099511627776 * (692643051461 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G001082P08LogUp - q11EdgeS005G001082P08LogDown) / q11EdgeS005G001082P08LogDown) = N3.frac (1) (1385286102922) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (8290501750337392568951151223384009326688241964777827525399083182091565719322895063586336983714141735153031652990089741567527569741091552040479388529133092864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((968323587049105812489510716151960238822640222512954493096677536394529386987419493474291589627691876360135124005453199112380622854704312 : Int) * 8290501750337392568951151223384009326688241964777827525399083182091565719322895063586336983714141735153031652990089741567527569741091552040479388529133092864 - (10349389256434216170824266934434034754697994218191349418802687682158471361289846259299945969401158215378864285914635037450477840963302726295528533 : Int) * 4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365) * (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) = (737445312022480612205643770278967463233487555796395528947361987468760781542353460511998293585339472019971790477765915175697185007294078344964579773974837648427 : Int) * 4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365 * 8290501750337392568951151223384009326688241964777827525399083182091565719322895063586336983714141735153031652990089741567527569741091552040479388529133092864 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2))))) = N3.frac (737445312022480612205643770278967463233487555796395528947361987468760781542353460511998293585339472019971790477765915175697185007294078344964579773974837648427) (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G001082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((737445312022480612205643770278967463233487555796395528947361987468760781542353460511998293585339472019971790477765915175697185007294078344964579773974837648427 : Int) * 1 + (0 : Int) * 3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640) * (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) = (737445312022480612205643770278967463233487555796395528947361987468760781542353460511998293585339472019971790477765915175697185007294078344964579773974837648427 : Int) * 3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2))))) + ((q11EdgeS005G001082P08LogK : Rat) * L2.lo)) = N3.frac (737445312022480612205643770278967463233487555796395528947361987468760781542353460511998293585339472019971790477765915175697185007294078344964579773974837648427) (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (8290501750337392568951151223384009326688241964777827525399083182091565719322895063586336983714141735153031652990089741567527569741091552040479388529133092864 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((968323587049105812489510716151960238822640222512954493096677536394529386987419493474291589627691876360135124005453199112380622854704312 : Int) * 8290501750337392568951151223384009326688241964777827525399083182091565719322895063586336983714141735153031652990089741567527569741091552040479388529133092864 + (10349389256434216170824266934434034754697994218191349418802687682158471361289846259299945969401158215378864285914635037450477840963302726295528533 : Int) * 4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365) * (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) = (737445312030449641933098116730502148773001762557512984495369326521238851057615483460191475205000430416410682303607640675851453986130946282506322873222394618837 : Int) * 4191140659551260011020993873529376698512327194241208242668236010230152212744479687976331274642324003845764497453876514498594664397694365 * 8290501750337392568951151223384009326688241964777827525399083182091565719322895063586336983714141735153031652990089741567527569741091552040479388529133092864 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2))))) = N3.frac (737445312030449641933098116730502148773001762557512984495369326521238851057615483460191475205000430416410682303607640675851453986130946282506322873222394618837) (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1385286102922 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((737445312030449641933098116730502148773001762557512984495369326521238851057615483460191475205000430416410682303607640675851453986130946282506322873222394618837 : Int) * 1385286102922 + (1 : Int) * 3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640) * (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) = (737445312032753745877508808798716903109798566783480971330840357425275421354184830684106940762042942703981981592433667779170785173099769824464491556163640959957 : Int) * 3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 * 1385286102922 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2))))) + ((q11EdgeS005G001082P08LogUp - q11EdgeS005G001082P08LogDown) / q11EdgeS005G001082P08LogDown)) = N3.frac (737445312032753745877508808798716903109798566783480971330840357425275421354184830684106940762042942703981981592433667779170785173099769824464491556163640959957) (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G001082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((737445312032753745877508808798716903109798566783480971330840357425275421354184830684106940762042942703981981592433667779170785173099769824464491556163640959957 : Int) * 1 + (0 : Int) * 3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640) * (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Int) = (737445312032753745877508808798716903109798566783480971330840357425275421354184830684106940762042942703981981592433667779170785173099769824464491556163640959957 : Int) * 3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2))))) + ((q11EdgeS005G001082P08LogUp - q11EdgeS005G001082P08LogDown) / q11EdgeS005G001082P08LogDown)) + ((q11EdgeS005G001082P08LogK : Rat) * L2.hi)) = N3.frac (737445312032753745877508808798716903109798566783480971330840357425275421354184830684106940762042942703981981592433667779170785173099769824464491556163640959957) (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Nat) := by decide +kernel
  have hInt113 : (254031808972 : Int) * 3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 ≤ (737445312022480612205643770278967463233487555796395528947361987468760781542353460511998293585339472019971790477765915175697185007294078344964579773974837648427 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (737445312022480612205643770278967463233487555796395528947361987468760781542353460511998293585339472019971790477765915175697185007294078344964579773974837648427 : Int) * 1099511627776 < ((254031808972 : Int)+1) * 3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2))))) + ((q11EdgeS005G001082P08LogK : Rat) * L2.lo))) = N3.frac (254031808972) 1099511627776 := root129_rdn_cert (254031808972 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 : Nat) := by decide +kernel
  have hInt117 : ((254031808977 : Int)-1) * 3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 < (737445312032753745877508808798716903109798566783480971330840357425275421354184830684106940762042942703981981592433667779170785173099769824464491556163640959957 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (737445312032753745877508808798716903109798566783480971330840357425275421354184830684106940762042942703981981592433667779170785173099769824464491556163640959957 : Int) * 1099511627776 ≤ (254031808977 : Int) * 3191843173879896139046193221002843590774973156439463597278647025105252801939314599480739738729944568033917186401184550503498114350320247535584564583716240752640 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2))))) + ((q11EdgeS005G001082P08LogUp - q11EdgeS005G001082P08LogDown) / q11EdgeS005G001082P08LogDown)) + ((q11EdgeS005G001082P08LogK : Rat) * L2.hi))) = N3.frac (254031808977) 1099511627776 := root129_rup_cert (254031808977 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G001082P08LogPositive.lo = N3.frac (63507952243) (274877906944) := by simp only [q11EdgeS005G001082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G001082P08LogPositive.hi = N3.frac (254031808977) (1099511627776) := by simp only [q11EdgeS005G001082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (254031808972 : Int) * 274877906944 = (63507952243 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2))))) + ((q11EdgeS005G001082P08LogK : Rat) * L2.lo))) = q11EdgeS005G001082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (254031808977 : Int) * 1099511627776 = (254031808977 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P08LogY * q11EdgeS005G001082P08LogP6) / ((1 : Rat) - (q11EdgeS005G001082P08LogY ^ 2))))) + ((q11EdgeS005G001082P08LogUp - q11EdgeS005G001082P08LogDown) / q11EdgeS005G001082P08LogDown)) + ((q11EdgeS005G001082P08LogK : Rat) * L2.hi))) = q11EdgeS005G001082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G001082P08LogValue : QI := ⟨((63507952243 : Rat) / 274877906944), ((254031808977 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P08LogValue_exact : logI q11EdgeS005G001082P08LogArgument = q11EdgeS005G001082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082P08LogArgument q11EdgeS005G001082P08LogK q11EdgeS005G001082P08LogPositive q11EdgeS005G001082P08LogValue q11EdgeS005G001082P08LogK_exact q11EdgeS005G001082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P08LogArgument = N3.frac (73006129424641600881707048992747572822578081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (73006129424641600881707048992747572822578081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P08LogPositive.lo = N3.frac (63507952243) (274877906944) := by simp only [q11EdgeS005G001082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082P08LogPositive.hi = N3.frac (254031808977) (1099511627776) := by simp only [q11EdgeS005G001082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082P08LogValue.lo = N3.frac (63507952243) (274877906944) := by simp only [q11EdgeS005G001082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082P08LogValue.hi = N3.frac (254031808977) (1099511627776) := by simp only [q11EdgeS005G001082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (63507952243 : Int) * 274877906944 = (63507952243 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P08LogPositive.lo = q11EdgeS005G001082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (254031808977 : Int) * 1099511627776 = (254031808977 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082P08LogPositive.hi = q11EdgeS005G001082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082P08AtanMagnitude : Rat := ((2124406240278356578991 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082P08AtanReduced : Rat := ((2124406240278356578991 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082P08AtanRatio : Rat := ((221573514263426315964 : Rat) / 35228612027678356578991)
def q11EdgeS005G001082P08AtanDown : Rat := ((6915476975 : Rat) / 1099511627776)
def q11EdgeS005G001082P08AtanUp : Rat := ((432217311 : Rat) / 68719476736)
def q11EdgeS005G001082P08AtanIndex : Nat := 1
theorem q11EdgeS005G001082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082P08AtanArgument = q11EdgeS005G001082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082P08AtanArgument = N3.frac (2124406240278356578991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (2124406240278356578991 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P08AtanMagnitude = N3.frac (2124406240278356578991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2124406240278356578991 : Int) * 8276051446850000000000 = (2124406240278356578991 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P08AtanArgument = q11EdgeS005G001082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082P08AtanMagnitude = q11EdgeS005G001082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G001082P08AtanMagnitude = N3.frac (2124406240278356578991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2124406240278356578991 : Int) * 1 ≤ (1 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G001082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P08AtanReduced = N3.frac (2124406240278356578991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2124406240278356578991 : Int) * 8276051446850000000000 = (2124406240278356578991 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P08AtanMagnitude = q11EdgeS005G001082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P08AtanIndex_exact : atIdx q11EdgeS005G001082P08AtanReduced = q11EdgeS005G001082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G001082P08AtanReduced = N3.frac (2124406240278356578991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 8276051446850000000000 ≤ (2124406240278356578991 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (2124406240278356578991 : Int) * 8 < (3 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G001082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G001082P08AtanIndex]
theorem q11EdgeS005G001082P08AtanRatio_exact : (q11EdgeS005G001082P08AtanReduced - (q11EdgeS005G001082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082P08AtanReduced * ((q11EdgeS005G001082P08AtanIndex : Rat) / 4)) = q11EdgeS005G001082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G001082P08AtanReduced = N3.frac (2124406240278356578991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G001082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G001082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2124406240278356578991 : Int) * 4 - (1 : Int) * 8276051446850000000000) * (8276051446850000000000 : Int) = (55393378565856578991 : Int) * 8276051446850000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082P08AtanReduced - ((q11EdgeS005G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (55393378565856578991) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2124406240278356578991 : Int) * (1 : Int) * (33104205787400000000000 : Int) = (2124406240278356578991 : Int) * 8276051446850000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P08AtanReduced * ((q11EdgeS005G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2124406240278356578991) (33104205787400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 33104205787400000000000 + (2124406240278356578991 : Int) * 1) * (33104205787400000000000 : Int) = (35228612027678356578991 : Int) * 1 * 33104205787400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082P08AtanReduced * ((q11EdgeS005G001082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (35228612027678356578991) (33104205787400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35228612027678356578991 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (35228612027678356578991 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (55393378565856578991 : Int) * 33104205787400000000000 * (35228612027678356578991 : Int) = (221573514263426315964 : Int) * 8276051446850000000000 * (35228612027678356578991 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082P08AtanReduced - ((q11EdgeS005G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P08AtanReduced * ((q11EdgeS005G001082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221573514263426315964) (35228612027678356578991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082P08AtanRatio = N3.frac (221573514263426315964) (35228612027678356578991) := by simp only [q11EdgeS005G001082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (35228612027678356578991 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (35228612027678356578991 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (221573514263426315964 : Int) * 35228612027678356578991 = (221573514263426315964 : Int) * 35228612027678356578991 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082P08AtanReduced - ((q11EdgeS005G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P08AtanReduced * ((q11EdgeS005G001082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082P08AtanDown_exact : rdn q11EdgeS005G001082P08AtanRatio = q11EdgeS005G001082P08AtanDown := by
  have hBridge1 : q11EdgeS005G001082P08AtanRatio = N3.frac (221573514263426315964) (35228612027678356578991) := by simp only [q11EdgeS005G001082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (35228612027678356578991 : Nat) := by decide +kernel
  have hInt3 : (6915476975 : Int) * 35228612027678356578991 ≤ (221573514263426315964 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (221573514263426315964 : Int) * 1099511627776 < ((6915476975 : Int)+1) * 35228612027678356578991 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082P08AtanRatio) = N3.frac (6915476975) 1099511627776 := root129_rdn_cert (6915476975 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6915476975 : Int) * 1099511627776 = (6915476975 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082P08AtanRatio) = q11EdgeS005G001082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082P08AtanUp_exact : rup q11EdgeS005G001082P08AtanRatio = q11EdgeS005G001082P08AtanUp := by
  have hBridge1 : q11EdgeS005G001082P08AtanRatio = N3.frac (221573514263426315964) (35228612027678356578991) := by simp only [q11EdgeS005G001082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (35228612027678356578991 : Nat) := by decide +kernel
  have hInt3 : ((6915476976 : Int)-1) * 35228612027678356578991 < (221573514263426315964 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (221573514263426315964 : Int) * 1099511627776 ≤ (6915476976 : Int) * 35228612027678356578991 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082P08AtanRatio) = N3.frac (6915476976) 1099511627776 := root129_rup_cert (6915476976 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P08AtanUp = N3.frac (432217311) (68719476736) := by simp only [q11EdgeS005G001082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6915476976 : Int) * 68719476736 = (432217311 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082P08AtanRatio) = q11EdgeS005G001082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082P08AtanH0 : Rat := ((162679597198059783273896670663165943835486535431591907466270561929392315448522840899619215693618117687184040333522128794563 : Rat) / (63 * 2 ^ 400))
def q11EdgeS005G001082P08AtanH1 : Rat := ((44854663117444419036516027535354871131020106988221479471801721749251714839791493959106717704120221 : Rat) / (63 * 2 ^ 320))
def q11EdgeS005G001082P08AtanH2 : Rat := ((111308219921085194504262577438898890549832655983622509458272427985669205263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G001082P08AtanH3 : Rat := ((13153110040906377501872816696866740454410007394909 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G001082P08AtanH4 : Rat := ((1208886691033163193219301 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G001082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P08AtanP1 : Rat := ((47823821791755150625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G001082P08AtanP2 : Rat := ((2287117930769554825512294791216437890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G001082P08AtanP3 : Rat := ((109378720337850983998573422432049853147841287192754150390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G001082P08AtanP4 : Rat := ((5230908429247610179686596334342701702828033561694075720181275829248199462890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G001082P08AtanP5 : Rat := ((250162032529327565215633372431905914883521717928503635114043574811873852176657338829135894775390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G001082P08AtanP6 : Rat := ((11963704462745816475152172932078114556831168682256415752484493108582773409065558819129260030087267961561679840087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G001082P08AtanH6_exact : hsum (-q11EdgeS005G001082P08AtanDown ^ 2) 6 0 = q11EdgeS005G001082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge8 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (-47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082P08AtanH5_exact : hsum (-q11EdgeS005G001082P08AtanDown ^ 2) 5 1 = q11EdgeS005G001082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge8 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (-47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-47823821791755150625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH6)) = q11EdgeS005G001082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P08AtanDown ^ 2) 5 0 q11EdgeS005G001082P08AtanH6 q11EdgeS005G001082P08AtanH5 q11EdgeS005G001082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b800a7aa06952fbc : q11EdgeS005G001082P08AtanH4 = N3.frac (1208886691033163193219301) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanH4_exact : hsum (-q11EdgeS005G001082P08AtanDown ^ 2) 4 2 = q11EdgeS005G001082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge8 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (-47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P08AtanH4 = N3.frac (1208886691033163193219301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b800a7aa06952fbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-47823821791755150625 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-4347620162886831875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH5) = N3.frac (-4347620162886831875) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-4347620162886831875 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208886691033163193219301 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH5)) = N3.frac (1208886691033163193219301) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208886691033163193219301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208886691033163193219301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH5)) = q11EdgeS005G001082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P08AtanDown ^ 2) 4 1 q11EdgeS005G001082P08AtanH5 q11EdgeS005G001082P08AtanH4 q11EdgeS005G001082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1e5d1a43ba1b3c0 : q11EdgeS005G001082P08AtanH3 = N3.frac (13153110040906377501872816696866740454410007394909) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanH3_exact : hsum (-q11EdgeS005G001082P08AtanDown ^ 2) 3 3 = q11EdgeS005G001082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge8 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (-47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P08AtanH3 = N3.frac (13153110040906377501872816696866740454410007394909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1e5d1a43ba1b3c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P08AtanH4 = N3.frac (1208886691033163193219301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b800a7aa06952fbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-47823821791755150625 : Int) * (1208886691033163193219301 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-57813581678394565763828225686674641912213125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH4) = N3.frac (-57813581678394565763828225686674641912213125) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-57813581678394565763828225686674641912213125 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13153110040906377501872816696866740454410007394909 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH4)) = N3.frac (13153110040906377501872816696866740454410007394909) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13153110040906377501872816696866740454410007394909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13153110040906377501872816696866740454410007394909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH4)) = q11EdgeS005G001082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P08AtanDown ^ 2) 3 2 q11EdgeS005G001082P08AtanH4 q11EdgeS005G001082P08AtanH3 q11EdgeS005G001082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8cac1cc67775aec5 : q11EdgeS005G001082P08AtanH2 = N3.frac (111308219921085194504262577438898890549832655983622509458272427985669205263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanH2_exact : hsum (-q11EdgeS005G001082P08AtanDown ^ 2) 2 4 = q11EdgeS005G001082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge8 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (-47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P08AtanH2 = N3.frac (111308219921085194504262577438898890549832655983622509458272427985669205263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8cac1cc67775aec5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P08AtanH3 = N3.frac (13153110040906377501872816696866740454410007394909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1e5d1a43ba1b3c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-47823821791755150625 : Int) * (13153110040906377501872816696866740454410007394909 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-629031990603651897033021580995189459765903908296980677752539153168125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH3) = N3.frac (-629031990603651897033021580995189459765903908296980677752539153168125) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-629031990603651897033021580995189459765903908296980677752539153168125 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111308219921085194504262577438898890549832655983622509458272427985669205263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH3)) = N3.frac (111308219921085194504262577438898890549832655983622509458272427985669205263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111308219921085194504262577438898890549832655983622509458272427985669205263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111308219921085194504262577438898890549832655983622509458272427985669205263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH3)) = q11EdgeS005G001082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P08AtanDown ^ 2) 2 3 q11EdgeS005G001082P08AtanH3 q11EdgeS005G001082P08AtanH2 q11EdgeS005G001082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73ec215e5dee5f7b : q11EdgeS005G001082P08AtanH1 = N3.frac (44854663117444419036516027535354871131020106988221479471801721749251714839791493959106717704120221) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanH1_exact : hsum (-q11EdgeS005G001082P08AtanDown ^ 2) 1 5 = q11EdgeS005G001082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge8 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (-47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P08AtanH1 = N3.frac (44854663117444419036516027535354871131020106988221479471801721749251714839791493959106717704120221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73ec215e5dee5f7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P08AtanH2 = N3.frac (111308219921085194504262577438898890549832655983622509458272427985669205263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8cac1cc67775aec5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-47823821791755150625 : Int) * (111308219921085194504262577438898890549832655983622509458272427985669205263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-1064636894692693779428294205723275636687981268228697086152015014899401601957591375486121547875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH2) = N3.frac (-1064636894692693779428294205723275636687981268228697086152015014899401601957591375486121547875) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-1064636894692693779428294205723275636687981268228697086152015014899401601957591375486121547875 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44854663117444419036516027535354871131020106988221479471801721749251714839791493959106717704120221 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH2)) = N3.frac (44854663117444419036516027535354871131020106988221479471801721749251714839791493959106717704120221) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44854663117444419036516027535354871131020106988221479471801721749251714839791493959106717704120221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44854663117444419036516027535354871131020106988221479471801721749251714839791493959106717704120221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH2)) = q11EdgeS005G001082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P08AtanDown ^ 2) 1 4 q11EdgeS005G001082P08AtanH2 q11EdgeS005G001082P08AtanH1 q11EdgeS005G001082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e045fe87f591fec4 : q11EdgeS005G001082P08AtanH0 = N3.frac (162679597198059783273896670663165943835486535431591907466270561929392315448522840899619215693618117687184040333522128794563) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanH0_exact : hsum (-q11EdgeS005G001082P08AtanDown ^ 2) 0 6 = q11EdgeS005G001082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge8 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (-47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P08AtanH0 = N3.frac (162679597198059783273896670663165943835486535431591907466270561929392315448522840899619215693618117687184040333522128794563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e045fe87f591fec4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P08AtanH1 = N3.frac (44854663117444419036516027535354871131020106988221479471801721749251714839791493959106717704120221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73ec215e5dee5f7b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-47823821791755150625 : Int) * (44854663117444419036516027535354871131020106988221479471801721749251714839791493959106717704120221 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-2145121415457874426237173023804247284929516649173842060977532668484738538154362048441563030565693277859500760963288125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH1) = N3.frac (-2145121415457874426237173023804247284929516649173842060977532668484738538154362048441563030565693277859500760963288125) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-2145121415457874426237173023804247284929516649173842060977532668484738538154362048441563030565693277859500760963288125 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162679597198059783273896670663165943835486535431591907466270561929392315448522840899619215693618117687184040333522128794563 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH1)) = N3.frac (162679597198059783273896670663165943835486535431591907466270561929392315448522840899619215693618117687184040333522128794563) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162679597198059783273896670663165943835486535431591907466270561929392315448522840899619215693618117687184040333522128794563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162679597198059783273896670663165943835486535431591907466270561929392315448522840899619215693618117687184040333522128794563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P08AtanDown ^ 2)) * q11EdgeS005G001082P08AtanH1)) = q11EdgeS005G001082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P08AtanDown ^ 2) 0 5 q11EdgeS005G001082P08AtanH1 q11EdgeS005G001082P08AtanH0 q11EdgeS005G001082P08AtanH1_exact hBridge33
theorem q11EdgeS005G001082P08AtanP0_exact : (q11EdgeS005G001082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G001082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e22a2af8a51e4ddf : q11EdgeS005G001082P08AtanP1 = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanP1_exact : (q11EdgeS005G001082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G001082P08AtanP1 = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e22a2af8a51e4ddf
  have hBridge2 : q11EdgeS005G001082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge10 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (47823821791755150625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P08AtanP0 * (q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47823821791755150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (47823821791755150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P08AtanP0 * (q11EdgeS005G001082P08AtanDown ^ 2)) = q11EdgeS005G001082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08AtanDown ^ 2) 0 q11EdgeS005G001082P08AtanP0 q11EdgeS005G001082P08AtanP1 q11EdgeS005G001082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_baec9aba77d5653c : q11EdgeS005G001082P08AtanP2 = N3.frac (2287117930769554825512294791216437890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanP2_exact : (q11EdgeS005G001082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G001082P08AtanP2 = N3.frac (2287117930769554825512294791216437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_baec9aba77d5653c
  have hBridge2 : q11EdgeS005G001082P08AtanP1 = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e22a2af8a51e4ddf
  have hBridge3 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge10 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47823821791755150625 : Int) * (47823821791755150625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2287117930769554825512294791216437890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P08AtanP1 * (q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (2287117930769554825512294791216437890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2287117930769554825512294791216437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2287117930769554825512294791216437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P08AtanP1 * (q11EdgeS005G001082P08AtanDown ^ 2)) = q11EdgeS005G001082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08AtanDown ^ 2) 1 q11EdgeS005G001082P08AtanP1 q11EdgeS005G001082P08AtanP2 q11EdgeS005G001082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_28e1e08560863be7 : q11EdgeS005G001082P08AtanP3 = N3.frac (109378720337850983998573422432049853147841287192754150390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanP3_exact : (q11EdgeS005G001082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G001082P08AtanP3 = N3.frac (109378720337850983998573422432049853147841287192754150390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28e1e08560863be7
  have hBridge2 : q11EdgeS005G001082P08AtanP2 = N3.frac (2287117930769554825512294791216437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_baec9aba77d5653c
  have hBridge3 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge10 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2287117930769554825512294791216437890625 : Int) * (47823821791755150625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (109378720337850983998573422432049853147841287192754150390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P08AtanP2 * (q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (109378720337850983998573422432049853147841287192754150390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109378720337850983998573422432049853147841287192754150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (109378720337850983998573422432049853147841287192754150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P08AtanP2 * (q11EdgeS005G001082P08AtanDown ^ 2)) = q11EdgeS005G001082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08AtanDown ^ 2) 2 q11EdgeS005G001082P08AtanP2 q11EdgeS005G001082P08AtanP3 q11EdgeS005G001082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_60561abeeeda7e0c : q11EdgeS005G001082P08AtanP4 = N3.frac (5230908429247610179686596334342701702828033561694075720181275829248199462890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanP4_exact : (q11EdgeS005G001082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G001082P08AtanP4 = N3.frac (5230908429247610179686596334342701702828033561694075720181275829248199462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60561abeeeda7e0c
  have hBridge2 : q11EdgeS005G001082P08AtanP3 = N3.frac (109378720337850983998573422432049853147841287192754150390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28e1e08560863be7
  have hBridge3 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge10 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109378720337850983998573422432049853147841287192754150390625 : Int) * (47823821791755150625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5230908429247610179686596334342701702828033561694075720181275829248199462890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P08AtanP3 * (q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (5230908429247610179686596334342701702828033561694075720181275829248199462890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5230908429247610179686596334342701702828033561694075720181275829248199462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5230908429247610179686596334342701702828033561694075720181275829248199462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P08AtanP3 * (q11EdgeS005G001082P08AtanDown ^ 2)) = q11EdgeS005G001082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08AtanDown ^ 2) 3 q11EdgeS005G001082P08AtanP3 q11EdgeS005G001082P08AtanP4 q11EdgeS005G001082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a66cbd22b5eefcca : q11EdgeS005G001082P08AtanP5 = N3.frac (250162032529327565215633372431905914883521717928503635114043574811873852176657338829135894775390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanP5_exact : (q11EdgeS005G001082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G001082P08AtanP5 = N3.frac (250162032529327565215633372431905914883521717928503635114043574811873852176657338829135894775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a66cbd22b5eefcca
  have hBridge2 : q11EdgeS005G001082P08AtanP4 = N3.frac (5230908429247610179686596334342701702828033561694075720181275829248199462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60561abeeeda7e0c
  have hBridge3 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge10 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5230908429247610179686596334342701702828033561694075720181275829248199462890625 : Int) * (47823821791755150625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (250162032529327565215633372431905914883521717928503635114043574811873852176657338829135894775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P08AtanP4 * (q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (250162032529327565215633372431905914883521717928503635114043574811873852176657338829135894775390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250162032529327565215633372431905914883521717928503635114043574811873852176657338829135894775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (250162032529327565215633372431905914883521717928503635114043574811873852176657338829135894775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P08AtanP4 * (q11EdgeS005G001082P08AtanDown ^ 2)) = q11EdgeS005G001082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08AtanDown ^ 2) 4 q11EdgeS005G001082P08AtanP4 q11EdgeS005G001082P08AtanP5 q11EdgeS005G001082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a30a025898d5432e : q11EdgeS005G001082P08AtanP6 = N3.frac (11963704462745816475152172932078114556831168682256415752484493108582773409065558819129260030087267961561679840087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanP6_exact : (q11EdgeS005G001082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G001082P08AtanP6 = N3.frac (11963704462745816475152172932078114556831168682256415752484493108582773409065558819129260030087267961561679840087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a30a025898d5432e
  have hBridge2 : q11EdgeS005G001082P08AtanP5 = N3.frac (250162032529327565215633372431905914883521717928503635114043574811873852176657338829135894775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a66cbd22b5eefcca
  have hBridge3 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6915476975 : Int) * (6915476975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47823821791755150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P08AtanDown ^ 2) = (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanDown) := pow_two q11EdgeS005G001082P08AtanDown
  have hBridge10 : (q11EdgeS005G001082P08AtanDown ^ 2) = N3.frac (47823821791755150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250162032529327565215633372431905914883521717928503635114043574811873852176657338829135894775390625 : Int) * (47823821791755150625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11963704462745816475152172932078114556831168682256415752484493108582773409065558819129260030087267961561679840087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P08AtanP5 * (q11EdgeS005G001082P08AtanDown ^ 2)) = N3.frac (11963704462745816475152172932078114556831168682256415752484493108582773409065558819129260030087267961561679840087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11963704462745816475152172932078114556831168682256415752484493108582773409065558819129260030087267961561679840087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11963704462745816475152172932078114556831168682256415752484493108582773409065558819129260030087267961561679840087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P08AtanP5 * (q11EdgeS005G001082P08AtanDown ^ 2)) = q11EdgeS005G001082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P08AtanDown ^ 2) 5 q11EdgeS005G001082P08AtanP5 q11EdgeS005G001082P08AtanP6 q11EdgeS005G001082P08AtanP5_exact hBridge19
def q11EdgeS005G001082P08AtanSeries : QI := ⟨((17680650261243129079243628031165672695473838008703796677330364642458896266468614726533965831501155609373769006471556208766863194866826369071369194104778193775 : Rat) / (819 * 2 ^ 520)), ((17680650263799841141952425679091775892900194541159703009331535470029008590446946287601414077635429701179195094030224463499190131451405990185341988552368129169 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS005G001082P08AtanShifted : QI := ⟨((336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059 : Rat) / (390529632568359375 * 2 ^ 520)), ((336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G001082P08AtanPositive : QI := ⟨((336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059 : Rat) / (390529632568359375 * 2 ^ 520)), ((336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G001082P08AtanValue : QI := ⟨((69068068613 : Rat) / 274877906944), ((138136137227 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_09b7283b763e5d41 : q11EdgeS005G001082P08AtanSeries.lo = N3.frac (17680650261243129079243628031165672695473838008703796677330364642458896266468614726533965831501155609373769006471556208766863194866826369071369194104778193775) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6616e204b539ef65 : q11EdgeS005G001082P08AtanSeries.hi = N3.frac (17680650263799841141952425679091775892900194541159703009331535470029008590446946287601414077635429701179195094030224463499190131451405990185341988552368129169) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanSeries_exact : atser q11EdgeS005G001082P08AtanRatio = q11EdgeS005G001082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082P08AtanRatio q11EdgeS005G001082P08AtanDown q11EdgeS005G001082P08AtanUp q11EdgeS005G001082P08AtanH0 q11EdgeS005G001082P08AtanP6 q11EdgeS005G001082P08AtanSeries
    q11EdgeS005G001082P08AtanDown_exact q11EdgeS005G001082P08AtanUp_exact q11EdgeS005G001082P08AtanH0_exact q11EdgeS005G001082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P08AtanDown = N3.frac (6915476975) (1099511627776) := by simp only [q11EdgeS005G001082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P08AtanUp = N3.frac (432217311) (68719476736) := by simp only [q11EdgeS005G001082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P08AtanH0 = N3.frac (162679597198059783273896670663165943835486535431591907466270561929392315448522840899619215693618117687184040333522128794563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e045fe87f591fec4
  have hBridge7 : q11EdgeS005G001082P08AtanP6 = N3.frac (11963704462745816475152172932078114556831168682256415752484493108582773409065558819129260030087267961561679840087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a30a025898d5432e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6915476975 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G001082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (6915476975 : Int) * (162679597198059783273896670663165943835486535431591907466270561929392315448522840899619215693618117687184040333522128794563 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (1125007008725456945904122544500282065198450323699695523679324660143024133226196504002904972396774747308561483513943602331784931686925 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanH0) = N3.frac (1125007008725456945904122544500282065198450323699695523679324660143024133226196504002904972396774747308561483513943602331784931686925) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6915476975 : Int) * (11963704462745816475152172932078114556831168682256415752484493108582773409065558819129260030087267961561679840087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (82734722747823439111490511533004440119178275984485334182333811136950344392035128279196587286856308828834981976449489593505859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanP6) = N3.frac (82734722747823439111490511533004440119178275984485334182333811136950344392035128279196587286856308828834981976449489593505859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (82734722747823439111490511533004440119178275984485334182333811136950344392035128279196587286856308828834981976449489593505859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (82734722747823439111490511533004440119178275984485334182333811136950344392035128279196587286856308828834981976449489593505859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanP6) / (13 : Rat)) = N3.frac (82734722747823439111490511533004440119178275984485334182333811136950344392035128279196587286856308828834981976449489593505859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((1125007008725456945904122544500282065198450323699695523679324660143024133226196504002904972396774747308561483513943602331784931686925 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (82734722747823439111490511533004440119178275984485334182333811136950344392035128279196587286856308828834981976449489593505859375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (17680650261243129079243628031165672695473838008703796677330364642458896266468614726533965831501155609373769006471556208766863194866826369071369194104778193775 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanH0) - ((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanP6) / (13 : Rat))) = N3.frac (17680650261243129079243628031165672695473838008703796677330364642458896266468614726533965831501155609373769006471556208766863194866826369071369194104778193775) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((1125007008725456945904122544500282065198450323699695523679324660143024133226196504002904972396774747308561483513943602331784931686925 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (82734722747823439111490511533004440119178275984485334182333811136950344392035128279196587286856308828834981976449489593505859375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (17680650261243129079243628041590247761699591336751601130488924097475359040513766833508026034756899002770195169650326206910758107300034098104004882886516475025 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanH0) + ((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanP6) / (13 : Rat))) = N3.frac (17680650261243129079243628041590247761699591336751601130488924097475359040513766833508026034756899002770195169650326206910758107300034098104004882886516475025) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((432217311 : Int) * 1099511627776 - (6915476975 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082P08AtanUp - q11EdgeS005G001082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((17680650261243129079243628041590247761699591336751601130488924097475359040513766833508026034756899002770195169650326206910758107300034098104004882886516475025 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (17680650263799841141952425679091775892900194541159703009331535470029008590446946287601414077635429701179195094030224463499190131451405990185341988552368129169 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanH0) + ((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P08AtanUp - q11EdgeS005G001082P08AtanDown)) = N3.frac (17680650263799841141952425679091775892900194541159703009331535470029008590446946287601414077635429701179195094030224463499190131451405990185341988552368129169) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G001082P08AtanSeries.lo = N3.frac (17680650261243129079243628031165672695473838008703796677330364642458896266468614726533965831501155609373769006471556208766863194866826369071369194104778193775) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09b7283b763e5d41
  have hBridge52 : q11EdgeS005G001082P08AtanSeries.hi = N3.frac (17680650263799841141952425679091775892900194541159703009331535470029008590446946287601414077635429701179195094030224463499190131451405990185341988552368129169) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6616e204b539ef65
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (17680650261243129079243628031165672695473838008703796677330364642458896266468614726533965831501155609373769006471556208766863194866826369071369194104778193775 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (17680650261243129079243628031165672695473838008703796677330364642458896266468614726533965831501155609373769006471556208766863194866826369071369194104778193775 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanH0) - ((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanP6) / (13 : Rat))) = q11EdgeS005G001082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (17680650263799841141952425679091775892900194541159703009331535470029008590446946287601414077635429701179195094030224463499190131451405990185341988552368129169 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (17680650263799841141952425679091775892900194541159703009331535470029008590446946287601414077635429701179195094030224463499190131451405990185341988552368129169 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanH0) + ((q11EdgeS005G001082P08AtanDown * q11EdgeS005G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P08AtanUp - q11EdgeS005G001082P08AtanDown)) = q11EdgeS005G001082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d855ddfcc727f9bb : q11EdgeS005G001082P08AtanShifted.lo = N3.frac (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec229db6e7275843 : q11EdgeS005G001082P08AtanShifted.hi = N3.frac (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanShifted_exact : atanS q11EdgeS005G001082P08AtanReduced = q11EdgeS005G001082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082P08AtanReduced q11EdgeS005G001082P08AtanRatio q11EdgeS005G001082P08AtanIndex q11EdgeS005G001082P08AtanSeries q11EdgeS005G001082P08AtanShifted
    q11EdgeS005G001082P08AtanIndex_exact q11EdgeS005G001082P08AtanRatio_exact q11EdgeS005G001082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P08AtanSeries.lo = N3.frac (17680650261243129079243628031165672695473838008703796677330364642458896266468614726533965831501155609373769006471556208766863194866826369071369194104778193775) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09b7283b763e5d41
  have hBridge9 : q11EdgeS005G001082P08AtanSeries.hi = N3.frac (17680650263799841141952425679091775892900194541159703009331535470029008590446946287601414077635429701179195094030224463499190131451405990185341988552368129169) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6616e204b539ef65
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (17680650261243129079243628031165672695473838008703796677330364642458896266468614726533965831501155609373769006471556208766863194866826369071369194104778193775 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G001082P08AtanSeries.lo) = N3.frac (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (17680650263799841141952425679091775892900194541159703009331535470029008590446946287601414077635429701179195094030224463499190131451405990185341988552368129169 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G001082P08AtanSeries.hi) = N3.frac (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082P08AtanShifted.lo = N3.frac (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d855ddfcc727f9bb
  have hBridge21 : q11EdgeS005G001082P08AtanShifted.hi = N3.frac (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec229db6e7275843
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G001082P08AtanSeries.lo) = q11EdgeS005G001082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G001082P08AtanSeries.hi) = q11EdgeS005G001082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_685bec51bf85b2c7 : q11EdgeS005G001082P08AtanPositive.lo = N3.frac (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d52a778fa70e55c : q11EdgeS005G001082P08AtanPositive.hi = N3.frac (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P08AtanPositive_exact : atanP q11EdgeS005G001082P08AtanMagnitude = q11EdgeS005G001082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082P08AtanMagnitude q11EdgeS005G001082P08AtanReduced q11EdgeS005G001082P08AtanShifted q11EdgeS005G001082P08AtanPositive
    q11EdgeS005G001082P08AtanReduced_exact q11EdgeS005G001082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P08AtanMagnitude = N3.frac (2124406240278356578991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2124406240278356578991 : Int) * 1 ≤ (1 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G001082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P08AtanShifted.lo = N3.frac (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d855ddfcc727f9bb
  have hBridge10 : q11EdgeS005G001082P08AtanShifted.hi = N3.frac (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec229db6e7275843
  have hBridge11 : q11EdgeS005G001082P08AtanPositive.lo = N3.frac (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_685bec51bf85b2c7
  have hBridge12 : q11EdgeS005G001082P08AtanPositive.hi = N3.frac (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d52a778fa70e55c
  have hInt13 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G001082P08AtanShifted.lo = q11EdgeS005G001082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt19 : (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G001082P08AtanShifted.hi = q11EdgeS005G001082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G001082P08AtanValue_exact : atanI q11EdgeS005G001082P08AtanArgument = q11EdgeS005G001082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082P08AtanArgument q11EdgeS005G001082P08AtanMagnitude q11EdgeS005G001082P08AtanPositive q11EdgeS005G001082P08AtanValue
    q11EdgeS005G001082P08AtanMagnitude_exact q11EdgeS005G001082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P08AtanArgument = N3.frac (2124406240278356578991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (2124406240278356578991 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P08AtanPositive.lo = N3.frac (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_685bec51bf85b2c7
  have hBridge10 : q11EdgeS005G001082P08AtanPositive.hi = N3.frac (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d52a778fa70e55c
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (276272274452 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 709115616848974197076465040647088682185712939998399550372075014036086052052180101880538170283982859841815586235167336371622511911723615762718640331719172701461376149732982784 rfl
  have hInt13 : (336813286154163601954009185293454455512039401684884139600202954188206636622408130979343845194144405505382238425551452709730676352762823994715054241278048325601965658917344059 : Int) * 1099511627776 < ((276272274452 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 631337837084495898693936140203813170647001977856235480921332801199280737575534128344160932523474892511472510915068512706651954643816452692619391716130299298538623850267017215 rfl
  have hBridge14 : (rdn q11EdgeS005G001082P08AtanPositive.lo) = N3.frac (276272274452) 1099511627776 := root129_rdn_cert (276272274452 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((276272274454 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 709115619796662520726646922985921273277095555067419921835162026922285811088672160581044215154043797617755840626661892868487016235512171682278505487957551847964231507617251327 rfl
  have hInt17 : (336813286155382737271015805191093287868490690521794181112189132747694684915651728550783782839740411135157191520634879917323989863473636775022049491321611151127486998891949253 : Int) * 1099511627776 ≤ (276272274454 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 631337834136807575043754257864980579555619362787215109458245788313080978539042069643654887653413954735532256523573956209787450320027896773059526559891920152035768492382748672 rfl
  have hBridge18 : (rup q11EdgeS005G001082P08AtanPositive.hi) = N3.frac (276272274454) 1099511627776 := root129_rup_cert (276272274454 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082P08AtanValue.lo = N3.frac (69068068613) (274877906944) := by simp only [q11EdgeS005G001082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082P08AtanValue.hi = N3.frac (138136137227) (549755813888) := by simp only [q11EdgeS005G001082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (276272274452 : Int) * 274877906944 = (69068068613 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082P08AtanPositive.lo) = q11EdgeS005G001082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (276272274454 : Int) * 549755813888 = (138136137227 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082P08AtanPositive.hi) = q11EdgeS005G001082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082P08 : EV := ⟨⟨((7240605641 : Rat) / 274877906944), ((3620302821 : Rat) / 137438953472)⟩, ⟨((63507952243 : Rat) / 549755813888), ((254031808977 : Rat) / 2199023255552)⟩, ⟨((69068068613 : Rat) / 274877906944), ((138136137227 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G001082P08AtU_exact : edge q11EdgeS005G001082P08U q11EdgeS005G001082Y = q11EdgeS005G001082P08 := by
  refine q11Edge082_exact q11EdgeS005G001082P08U q11EdgeS005G001082Y q11EdgeS005G001082P08LogArgument q11EdgeS005G001082P08AtanArgument q11EdgeS005G001082P08LogValue q11EdgeS005G001082P08AtanValue q11EdgeS005G001082P08
    q11EdgeS005G001082P08LogArgument_exact q11EdgeS005G001082P08AtanArgument_exact q11EdgeS005G001082P08LogValue_exact q11EdgeS005G001082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P08U = N3.frac (2124406240278356578991) (7612193800686790045000) := by simp only [q11EdgeS005G001082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (2124406240278356578991 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082P08LogValue.lo = N3.frac (63507952243) (274877906944) := by simp only [q11EdgeS005G001082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082P08LogValue.hi = N3.frac (254031808977) (1099511627776) := by simp only [q11EdgeS005G001082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (63507952243 : Int) * (549755813888 : Int) = (63507952243 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.lo) = N3.frac (63507952243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (254031808977 : Int) * (2199023255552 : Int) = (254031808977 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.hi) = N3.frac (254031808977) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082P08AtanValue.lo = N3.frac (69068068613) (274877906944) := by simp only [q11EdgeS005G001082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082P08AtanValue.hi = N3.frac (138136137227) (549755813888) := by simp only [q11EdgeS005G001082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((63507952243 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-486247861645 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.lo) - (1 : Rat)) = N3.frac (-486247861645) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (836969559673950862911830228992000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2124406240278356578991 : Int) * (-486247861645 : Int) * (836969559673950862911830228992000 : Int) = (-206597598320128991221838256340039 : Int) * 7612193800686790045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.lo) - (1 : Rat))) = N3.frac (-206597598320128991221838256340039) (836969559673950862911830228992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3269412342476370558249336832 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (69068068613 : Int) * (3269412342476370558249336832 : Int) = (893142014337115191748515625 : Int) * 1522438760137358009 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082P08AtanValue.lo) = N3.frac (893142014337115191748515625) (3269412342476370558249336832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (836969559673950862911830228992000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3269412342476370558249336832 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (836969559673950862911830228992000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-206597598320128991221838256340039 : Int) * 3269412342476370558249336832 + (893142014337115191748515625 : Int) * 836969559673950862911830228992000) * (836969559673950862911830228992000 : Int) = (22046757350172497865781743659961 : Int) * 836969559673950862911830228992000 * 3269412342476370558249336832 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P08AtanValue.lo)) = N3.frac (22046757350172497865781743659961) (836969559673950862911830228992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((254031808977 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1944991446575 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1944991446575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (669575647739160690329464183193600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2124406240278356578991 : Int) * (-1944991446575 : Int) * (669575647739160690329464183193600 : Int) = (-165278078655678311729414933756233 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.hi) - (1 : Rat))) = N3.frac (-165278078655678311729414933756233) (669575647739160690329464183193600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (138136137227 : Int) * (6538824684952741116498673664 : Int) = (1786284028687161713882734375 : Int) * 1522438760137358009 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082P08AtanValue.hi) = N3.frac (1786284028687161713882734375) (6538824684952741116498673664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (669575647739160690329464183193600 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (669575647739160690329464183193600 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-165278078655678311729414933756233 : Int) * 6538824684952741116498673664 + (1786284028687161713882734375 : Int) * 669575647739160690329464183193600) * (669575647739160690329464183193600 : Int) = (17637405881887047772177066243767 : Int) * 669575647739160690329464183193600 * 6538824684952741116498673664 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P08AtanValue.hi)) = N3.frac (17637405881887047772177066243767) (669575647739160690329464183193600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (836969559673950862911830228992000 : Nat) := by decide +kernel
  have hInt79 : (28962422564 : Int) * 836969559673950862911830228992000 ≤ (22046757350172497865781743659961 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (22046757350172497865781743659961 : Int) * 1099511627776 < ((28962422564 : Int)+1) * 836969559673950862911830228992000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P08AtanValue.lo))) = N3.frac (28962422564) 1099511627776 := root129_rdn_cert (28962422564 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (669575647739160690329464183193600 : Nat) := by decide +kernel
  have hInt83 : ((28962422568 : Int)-1) * 669575647739160690329464183193600 < (17637405881887047772177066243767 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (17637405881887047772177066243767 : Int) * 1099511627776 ≤ (28962422568 : Int) * 669575647739160690329464183193600 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P08AtanValue.hi))) = N3.frac (28962422568) 1099511627776 := root129_rup_cert (28962422568 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082P08.g.lo = N3.frac (7240605641) (274877906944) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (28962422564 : Int) * 274877906944 = (7240605641 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P08AtanValue.lo))) = q11EdgeS005G001082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082P08.g.hi = N3.frac (3620302821) (137438953472) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (28962422568 : Int) * 137438953472 = (3620302821 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P08AtanValue.hi))) = q11EdgeS005G001082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082P08.l.lo = N3.frac (63507952243) (549755813888) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (63507952243 : Int) * 549755813888 = (63507952243 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.lo) = q11EdgeS005G001082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082P08.l.hi = N3.frac (254031808977) (2199023255552) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (254031808977 : Int) * 2199023255552 = (254031808977 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P08LogValue.hi) = q11EdgeS005G001082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082P08.a.lo = N3.frac (69068068613) (274877906944) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (69068068613 : Int) * 274877906944 = (69068068613 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082P08AtanValue.lo = q11EdgeS005G001082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082P08.a.hi = N3.frac (138136137227) (549755813888) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (138136137227 : Int) * 549755813888 = (138136137227 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082P08AtanValue.hi = q11EdgeS005G001082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082P08_exact : edge (q11EdgeS005G001082X - pinnedEdge 8) q11EdgeS005G001082Y = q11EdgeS005G001082P08 := by
  rw [q11EdgeS005G001082P08U_exact]
  exact q11EdgeS005G001082P08AtU_exact

end Li2Lean.P0.Q11Data
end
