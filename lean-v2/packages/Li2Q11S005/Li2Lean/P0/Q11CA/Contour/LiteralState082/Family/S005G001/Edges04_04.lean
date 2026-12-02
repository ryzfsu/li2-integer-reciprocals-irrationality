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

def q11EdgeS005G001082P04U : Rat := ((5930503140621751601491 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082P04LogArgument : Rat := ((103663895051832437625193883417436623273423081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082P04AtanArgument : Rat := ((5930503140621751601491 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082P04U_exact : q11EdgeS005G001082X - pinnedEdge 4 = q11EdgeS005G001082P04U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 32 - (24 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (5930503140621751601491 : Int) * 7612193800686790045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X - pinnedEdge 4) = N3.frac (5930503140621751601491) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082P04U = N3.frac (5930503140621751601491) (7612193800686790045000) := by simp only [q11EdgeS005G001082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5930503140621751601491 : Int) * 7612193800686790045000 = (5930503140621751601491 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X - pinnedEdge 4) = q11EdgeS005G001082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082P04LogArgument_exact : q11EdgeS005G001082P04U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082P04LogArgument := by
  have hBridge1 : q11EdgeS005G001082P04U = N3.frac (5930503140621751601491) (7612193800686790045000) := by simp only [q11EdgeS005G001082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5930503140621751601491 : Int) * (5930503140621751601491 : Int) * (57945494459214397845373122565911102025000000 : Int) = (35170867500924459250271383417436623273423081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P04U * q11EdgeS005G001082P04U) = N3.frac (35170867500924459250271383417436623273423081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04U ^ 2) = (q11EdgeS005G001082P04U * q11EdgeS005G001082P04U) := pow_two q11EdgeS005G001082P04U
  have hBridge8 : (q11EdgeS005G001082P04U ^ 2) = N3.frac (35170867500924459250271383417436623273423081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35170867500924459250271383417436623273423081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (103663895051832437625193883417436623273423081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082P04U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (103663895051832437625193883417436623273423081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082P04LogArgument = N3.frac (103663895051832437625193883417436623273423081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (103663895051832437625193883417436623273423081 : Int) * 57945494459214397845373122565911102025000000 = (103663895051832437625193883417436623273423081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082P04U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082P04AtanArgument_exact : q11EdgeS005G001082P04U / q11EdgeS005G001082Y = q11EdgeS005G001082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G001082P04U = N3.frac (5930503140621751601491) (7612193800686790045000) := by simp only [q11EdgeS005G001082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5930503140621751601491 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (5930503140621751601491 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P04U / q11EdgeS005G001082Y) = N3.frac (5930503140621751601491) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082P04AtanArgument = N3.frac (5930503140621751601491) (8276051446850000000000) := by simp only [q11EdgeS005G001082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5930503140621751601491 : Int) * 8276051446850000000000 = (5930503140621751601491 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P04U / q11EdgeS005G001082Y) = q11EdgeS005G001082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082P04LogK : Int := 1
def q11EdgeS005G001082P04LogDown : Rat := ((983507510409 : Rat) / 1099511627776)
def q11EdgeS005G001082P04LogUp : Rat := ((491753755205 : Rat) / 549755813888)
def q11EdgeS005G001082P04LogY : Rat := ((-116004117367 : Rat) / 2083019138185)
theorem q11EdgeS005G001082P04LogK_exact : logRed q11EdgeS005G001082P04LogArgument = q11EdgeS005G001082P04LogK := by
  have hBridge1 : q11EdgeS005G001082P04LogArgument = N3.frac (103663895051832437625193883417436623273423081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (28304297500873869043561037093889730063311321 : Int) * 103663895051832437625193883417436623273423081 + (-50636097819678726597986383768090605740200538 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082P04LogArgument.num = (103663895051832437625193883417436623273423081 : Int) ∧ q11EdgeS005G001082P04LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (28304297500873869043561037093889730063311321) (-50636097819678726597986383768090605740200538) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 103663895051832437625193883417436623273423081 := by decide +kernel
  have hInt6 : (103663895051832437625193883417436623273423081 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 103663895051832437625193883417436623273423081 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 57945494459214397845373122565911102025000000 := by decide +kernel
  have hInt9 : (57945494459214397845373122565911102025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 57945494459214397845373122565911102025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (115890988918428795690746245131822204050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (103663895051832437625193883417436623273423081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (103663895051832437625193883417436623273423081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P04LogArgument / pow2z (1 : Int)) = N3.frac (103663895051832437625193883417436623273423081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (115890988918428795690746245131822204050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (103663895051832437625193883417436623273423081 : Int) * 3 ≤ (4 : Int) * 115890988918428795690746245131822204050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (115890988918428795690746245131822204050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 115890988918428795690746245131822204050000000 ≤ (103663895051832437625193883417436623273423081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 103663895051832437625193883417436623273423081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G001082P04LogDown_exact : rdn (q11EdgeS005G001082P04LogArgument / pow2z q11EdgeS005G001082P04LogK) = q11EdgeS005G001082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P04LogArgument = N3.frac (103663895051832437625193883417436623273423081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115890988918428795690746245131822204050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103663895051832437625193883417436623273423081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (103663895051832437625193883417436623273423081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P04LogArgument / pow2z q11EdgeS005G001082P04LogK) = N3.frac (103663895051832437625193883417436623273423081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115890988918428795690746245131822204050000000 : Nat) := by decide +kernel
  have hInt17 : (983507510409 : Int) * 115890988918428795690746245131822204050000000 ≤ (103663895051832437625193883417436623273423081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (103663895051832437625193883417436623273423081 : Int) * 1099511627776 < ((983507510409 : Int)+1) * 115890988918428795690746245131822204050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082P04LogArgument / pow2z q11EdgeS005G001082P04LogK)) = N3.frac (983507510409) 1099511627776 := root129_rdn_cert (983507510409 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P04LogDown = N3.frac (983507510409) (1099511627776) := by simp only [q11EdgeS005G001082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (983507510409 : Int) * 1099511627776 = (983507510409 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082P04LogArgument / pow2z q11EdgeS005G001082P04LogK)) = q11EdgeS005G001082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P04LogUp_exact : rup (q11EdgeS005G001082P04LogArgument / pow2z q11EdgeS005G001082P04LogK) = q11EdgeS005G001082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P04LogArgument = N3.frac (103663895051832437625193883417436623273423081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115890988918428795690746245131822204050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103663895051832437625193883417436623273423081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (103663895051832437625193883417436623273423081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P04LogArgument / pow2z q11EdgeS005G001082P04LogK) = N3.frac (103663895051832437625193883417436623273423081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115890988918428795690746245131822204050000000 : Nat) := by decide +kernel
  have hInt17 : ((983507510410 : Int)-1) * 115890988918428795690746245131822204050000000 < (103663895051832437625193883417436623273423081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (103663895051832437625193883417436623273423081 : Int) * 1099511627776 ≤ (983507510410 : Int) * 115890988918428795690746245131822204050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082P04LogArgument / pow2z q11EdgeS005G001082P04LogK)) = N3.frac (983507510410) 1099511627776 := root129_rup_cert (983507510410 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P04LogUp = N3.frac (491753755205) (549755813888) := by simp only [q11EdgeS005G001082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (983507510410 : Int) * 549755813888 = (491753755205 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082P04LogArgument / pow2z q11EdgeS005G001082P04LogK)) = q11EdgeS005G001082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P04LogY_exact : logCoordinate q11EdgeS005G001082P04LogDown = q11EdgeS005G001082P04LogY := by
  have hBridge1 : q11EdgeS005G001082P04LogDown = N3.frac (983507510409) (1099511627776) := by simp only [q11EdgeS005G001082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((983507510409 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-116004117367 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082P04LogDown - (1 : Rat)) = N3.frac (-116004117367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((983507510409 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2083019138185 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P04LogDown + (1 : Rat)) = N3.frac (2083019138185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-116004117367 : Int) * 1099511627776 * (2083019138185 : Int) = (-116004117367 : Int) * 1099511627776 * (2083019138185 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082P04LogDown - (1 : Rat)) / (q11EdgeS005G001082P04LogDown + (1 : Rat))) = N3.frac (-116004117367) (2083019138185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082P04LogDown = ((q11EdgeS005G001082P04LogDown - (1 : Rat)) / (q11EdgeS005G001082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082P04LogDown = N3.frac (-116004117367) (2083019138185) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-116004117367 : Int) * 2083019138185 = (-116004117367 : Int) * 2083019138185 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082P04LogDown = q11EdgeS005G001082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082P04LogH0 : Rat := ((1066879614250280642175771245954349649557263064732357051659347857494565342533981434949179920631946877658965327639680455474487612 : Rat) / 1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125)
def q11EdgeS005G001082P04LogH1 : Rat := ((82028970032087162475165610713628346357234118180697205061333167637311824915170013758847827509821691783 : Rat) / 245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125)
def q11EdgeS005G001082P04LogH2 : Rat := ((11347132874066057289591745732587541602030449382933020025450819688763054754272 : Rat) / 56609953148001070201814130244119842644875443611794908971622728369045109953125)
def q11EdgeS005G001082P04LogH3 : Rat := ((1868345699755220812171765323221996585477758367206223 : Rat) / 13046868200733546295471290267593640545788633946983125)
def q11EdgeS005G001082P04LogH4 : Rat := ((47849768627709651775150676 : Rat) / 429557904274453032384328275)
def q11EdgeS005G001082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P04LogP1 : Rat := ((13456955246096711012689 : Rat) / 4338968730044980125094225)
def q11EdgeS005G001082P04LogP2 : Rat := ((181089644495449792055111775252963331919010721 : Rat) / 18826649640308147612512684368821992129565128350625)
def q11EdgeS005G001082P04LogP3 : Rat := ((2436915241506831465232291468948942212796973222069263530558958038769 : Rat) / 81688244080809625110842900785165718102273367405187458833510430546962640625)
def q11EdgeS005G001082P04LogP4 : Rat := ((32793459343488389171738935968987778619235144733481434658372185452247138262324007312939841 : Rat) / 354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625)
def q11EdgeS005G001082P04LogP5 : Rat := ((441300114750015283267406180545040395236695152997323036951382273392493766535025308553659711509226939756844642449 : Rat) / 1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625)
def q11EdgeS005G001082P04LogP6 : Rat := ((5938555894288298725742743506221422534469166677429852466159504435490162355513959200416661963471407168962553401522469678244486907035361 : Rat) / 6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625)
theorem q11EdgeS005G001082P04LogH6_exact : hsum (q11EdgeS005G001082P04LogY ^ 2) 6 0 = q11EdgeS005G001082P04LogH6 := by
  have hBridge1 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge8 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082P04LogH5_exact : hsum (q11EdgeS005G001082P04LogY ^ 2) 5 1 = q11EdgeS005G001082P04LogH5 := by
  have hBridge1 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge8 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13456955246096711012689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4338968730044980125094225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH6)) = q11EdgeS005G001082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 5 0 q11EdgeS005G001082P04LogH6 q11EdgeS005G001082P04LogH5 q11EdgeS005G001082P04LogH6_exact hBridge32
theorem q11EdgeS005G001082P04LogH4_exact : hsum (q11EdgeS005G001082P04LogY ^ 2) 4 2 = q11EdgeS005G001082P04LogH4 := by
  have hBridge1 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge8 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P04LogH4 = N3.frac (47849768627709651775150676) (429557904274453032384328275) := by simp only [q11EdgeS005G001082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47728656030494781376036475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13456955246096711012689 : Int) * (1 : Int) * (47728656030494781376036475 : Int) = (13456955246096711012689 : Int) * 4338968730044980125094225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH5) = N3.frac (13456955246096711012689) (47728656030494781376036475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47728656030494781376036475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (429557904274453032384328275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47728656030494781376036475 + (13456955246096711012689 : Int) * 9) * (429557904274453032384328275 : Int) = (47849768627709651775150676 : Int) * 9 * 47728656030494781376036475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH5)) = N3.frac (47849768627709651775150676) (429557904274453032384328275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429557904274453032384328275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (429557904274453032384328275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47849768627709651775150676 : Int) * 429557904274453032384328275 = (47849768627709651775150676 : Int) * 429557904274453032384328275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH5)) = q11EdgeS005G001082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 4 1 q11EdgeS005G001082P04LogH5 q11EdgeS005G001082P04LogH4 q11EdgeS005G001082P04LogH5_exact hBridge32
theorem q11EdgeS005G001082P04LogH3_exact : hsum (q11EdgeS005G001082P04LogY ^ 2) 3 3 = q11EdgeS005G001082P04LogH3 := by
  have hBridge1 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge8 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P04LogH3 = N3.frac (1868345699755220812171765323221996585477758367206223) (13046868200733546295471290267593640545788633946983125) := by simp only [q11EdgeS005G001082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P04LogH4 = N3.frac (47849768627709651775150676) (429557904274453032384328275) := by simp only [q11EdgeS005G001082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (429557904274453032384328275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1863838314390506613638755752513377220826947706711875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13456955246096711012689 : Int) * (47849768627709651775150676 : Int) * (1863838314390506613638755752513377220826947706711875 : Int) = (643912194959171219001367244088480664401522927764 : Int) * 4338968730044980125094225 * 429557904274453032384328275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH4) = N3.frac (643912194959171219001367244088480664401522927764) (1863838314390506613638755752513377220826947706711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1863838314390506613638755752513377220826947706711875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13046868200733546295471290267593640545788633946983125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1863838314390506613638755752513377220826947706711875 + (643912194959171219001367244088480664401522927764 : Int) * 7) * (13046868200733546295471290267593640545788633946983125 : Int) = (1868345699755220812171765323221996585477758367206223 : Int) * 7 * 1863838314390506613638755752513377220826947706711875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH4)) = N3.frac (1868345699755220812171765323221996585477758367206223) (13046868200733546295471290267593640545788633946983125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13046868200733546295471290267593640545788633946983125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13046868200733546295471290267593640545788633946983125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1868345699755220812171765323221996585477758367206223 : Int) * 13046868200733546295471290267593640545788633946983125 = (1868345699755220812171765323221996585477758367206223 : Int) * 13046868200733546295471290267593640545788633946983125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH4)) = q11EdgeS005G001082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 3 2 q11EdgeS005G001082P04LogH4 q11EdgeS005G001082P04LogH3 q11EdgeS005G001082P04LogH4_exact hBridge32
theorem q11EdgeS005G001082P04LogH2_exact : hsum (q11EdgeS005G001082P04LogY ^ 2) 2 4 = q11EdgeS005G001082P04LogH2 := by
  have hBridge1 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge8 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P04LogH2 = N3.frac (11347132874066057289591745732587541602030449382933020025450819688763054754272) (56609953148001070201814130244119842644875443611794908971622728369045109953125) := by simp only [q11EdgeS005G001082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P04LogH3 = N3.frac (1868345699755220812171765323221996585477758367206223) (13046868200733546295471290267593640545788633946983125) := by simp only [q11EdgeS005G001082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13046868200733546295471290267593640545788633946983125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56609953148001070201814130244119842644875443611794908971622728369045109953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13456955246096711012689 : Int) * (1868345699755220812171765323221996585477758367206223 : Int) * (56609953148001070201814130244119842644875443611794908971622728369045109953125 : Int) = (25142244465843249228919683763573073055360660574038231126274014954032763647 : Int) * 4338968730044980125094225 * 13046868200733546295471290267593640545788633946983125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH3) = N3.frac (25142244465843249228919683763573073055360660574038231126274014954032763647) (56609953148001070201814130244119842644875443611794908971622728369045109953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56609953148001070201814130244119842644875443611794908971622728369045109953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (56609953148001070201814130244119842644875443611794908971622728369045109953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56609953148001070201814130244119842644875443611794908971622728369045109953125 + (25142244465843249228919683763573073055360660574038231126274014954032763647 : Int) * 5) * (56609953148001070201814130244119842644875443611794908971622728369045109953125 : Int) = (11347132874066057289591745732587541602030449382933020025450819688763054754272 : Int) * 5 * 56609953148001070201814130244119842644875443611794908971622728369045109953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH3)) = N3.frac (11347132874066057289591745732587541602030449382933020025450819688763054754272) (56609953148001070201814130244119842644875443611794908971622728369045109953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56609953148001070201814130244119842644875443611794908971622728369045109953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56609953148001070201814130244119842644875443611794908971622728369045109953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11347132874066057289591745732587541602030449382933020025450819688763054754272 : Int) * 56609953148001070201814130244119842644875443611794908971622728369045109953125 = (11347132874066057289591745732587541602030449382933020025450819688763054754272 : Int) * 56609953148001070201814130244119842644875443611794908971622728369045109953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH3)) = q11EdgeS005G001082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 2 3 q11EdgeS005G001082P04LogH3 q11EdgeS005G001082P04LogH2 q11EdgeS005G001082P04LogH3_exact hBridge32
theorem q11EdgeS005G001082P04LogH1_exact : hsum (q11EdgeS005G001082P04LogY ^ 2) 1 5 = q11EdgeS005G001082P04LogH1 := by
  have hBridge1 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge8 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P04LogH1 = N3.frac (82028970032087162475165610713628346357234118180697205061333167637311824915170013758847827509821691783) (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125) := by simp only [q11EdgeS005G001082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P04LogH2 = N3.frac (11347132874066057289591745732587541602030449382933020025450819688763054754272) (56609953148001070201814130244119842644875443611794908971622728369045109953125) := by simp only [q11EdgeS005G001082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56609953148001070201814130244119842644875443611794908971622728369045109953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13456955246096711012689 : Int) * (11347132874066057289591745732587541602030449382933020025450819688763054754272 : Int) * (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 : Int) = (152697859257819679705075755439999939384860835412075248876550669045418542252351246129966801168957408 : Int) * 4338968730044980125094225 * 56609953148001070201814130244119842644875443611794908971622728369045109953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH2) = N3.frac (152697859257819679705075755439999939384860835412075248876550669045418542252351246129966801168957408) (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 + (152697859257819679705075755439999939384860835412075248876550669045418542252351246129966801168957408 : Int) * 3) * (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 : Int) = (82028970032087162475165610713628346357234118180697205061333167637311824915170013758847827509821691783 : Int) * 3 * 245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH2)) = N3.frac (82028970032087162475165610713628346357234118180697205061333167637311824915170013758847827509821691783) (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (82028970032087162475165610713628346357234118180697205061333167637311824915170013758847827509821691783 : Int) * 245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 = (82028970032087162475165610713628346357234118180697205061333167637311824915170013758847827509821691783 : Int) * 245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH2)) = q11EdgeS005G001082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 1 4 q11EdgeS005G001082P04LogH2 q11EdgeS005G001082P04LogH1 q11EdgeS005G001082P04LogH2_exact hBridge32
theorem q11EdgeS005G001082P04LogH0_exact : hsum (q11EdgeS005G001082P04LogY ^ 2) 0 6 = q11EdgeS005G001082P04LogH0 := by
  have hBridge1 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge8 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P04LogH0 = N3.frac (1066879614250280642175771245954349649557263064732357051659347857494565342533981434949179920631946877658965327639680455474487612) (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125) := by simp only [q11EdgeS005G001082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P04LogH1 = N3.frac (82028970032087162475165610713628346357234118180697205061333167637311824915170013758847827509821691783) (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125) := by simp only [q11EdgeS005G001082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13456955246096711012689 : Int) * (82028970032087162475165610713628346357234118180697205061333167637311824915170013758847827509821691783 : Int) * (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 : Int) = (1103860178605205234161072992118844525231388802051701785317962254984274214628659249683240204873222368596159392524153160034487 : Int) * 4338968730044980125094225 * 245628816518488028386381604874565039253547772035855389437369850904799219118752987538153582125958203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH1) = N3.frac (1103860178605205234161072992118844525231388802051701785317962254984274214628659249683240204873222368596159392524153160034487) (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 + (1103860178605205234161072992118844525231388802051701785317962254984274214628659249683240204873222368596159392524153160034487 : Int) * 1) * (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 : Int) = (1066879614250280642175771245954349649557263064732357051659347857494565342533981434949179920631946877658965327639680455474487612 : Int) * 1 * 1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH1)) = N3.frac (1066879614250280642175771245954349649557263064732357051659347857494565342533981434949179920631946877658965327639680455474487612) (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1066879614250280642175771245954349649557263064732357051659347857494565342533981434949179920631946877658965327639680455474487612 : Int) * 1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 = (1066879614250280642175771245954349649557263064732357051659347857494565342533981434949179920631946877658965327639680455474487612 : Int) * 1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P04LogY ^ 2) * q11EdgeS005G001082P04LogH1)) = q11EdgeS005G001082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 0 5 q11EdgeS005G001082P04LogH1 q11EdgeS005G001082P04LogH0 q11EdgeS005G001082P04LogH1_exact hBridge32
theorem q11EdgeS005G001082P04LogP0_exact : (q11EdgeS005G001082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P04LogP0 := by
  have hBridge1 : q11EdgeS005G001082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082P04LogP1_exact : (q11EdgeS005G001082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P04LogP1 := by
  have hBridge1 : q11EdgeS005G001082P04LogP1 = N3.frac (13456955246096711012689) (4338968730044980125094225) := by simp only [q11EdgeS005G001082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge10 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (13456955246096711012689 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 1 * 4338968730044980125094225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P04LogP0 * (q11EdgeS005G001082P04LogY ^ 2)) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13456955246096711012689 : Int) * 4338968730044980125094225 = (13456955246096711012689 : Int) * 4338968730044980125094225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P04LogP0 * (q11EdgeS005G001082P04LogY ^ 2)) = q11EdgeS005G001082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 0 q11EdgeS005G001082P04LogP0 q11EdgeS005G001082P04LogP1 q11EdgeS005G001082P04LogP0_exact hBridge19
theorem q11EdgeS005G001082P04LogP2_exact : (q11EdgeS005G001082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P04LogP2 := by
  have hBridge1 : q11EdgeS005G001082P04LogP2 = N3.frac (181089644495449792055111775252963331919010721) (18826649640308147612512684368821992129565128350625) := by simp only [q11EdgeS005G001082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P04LogP1 = N3.frac (13456955246096711012689) (4338968730044980125094225) := by simp only [q11EdgeS005G001082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge10 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge9.trans hBridge8
  have hInt11 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18826649640308147612512684368821992129565128350625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13456955246096711012689 : Int) * (13456955246096711012689 : Int) * (18826649640308147612512684368821992129565128350625 : Int) = (181089644495449792055111775252963331919010721 : Int) * 4338968730044980125094225 * 4338968730044980125094225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P04LogP1 * (q11EdgeS005G001082P04LogY ^ 2)) = N3.frac (181089644495449792055111775252963331919010721) (18826649640308147612512684368821992129565128350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18826649640308147612512684368821992129565128350625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18826649640308147612512684368821992129565128350625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (181089644495449792055111775252963331919010721 : Int) * 18826649640308147612512684368821992129565128350625 = (181089644495449792055111775252963331919010721 : Int) * 18826649640308147612512684368821992129565128350625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P04LogP1 * (q11EdgeS005G001082P04LogY ^ 2)) = q11EdgeS005G001082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 1 q11EdgeS005G001082P04LogP1 q11EdgeS005G001082P04LogP2 q11EdgeS005G001082P04LogP1_exact hBridge19
theorem q11EdgeS005G001082P04LogP3_exact : (q11EdgeS005G001082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P04LogP3 := by
  have hBridge1 : q11EdgeS005G001082P04LogP3 = N3.frac (2436915241506831465232291468948942212796973222069263530558958038769) (81688244080809625110842900785165718102273367405187458833510430546962640625) := by simp only [q11EdgeS005G001082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P04LogP2 = N3.frac (181089644495449792055111775252963331919010721) (18826649640308147612512684368821992129565128350625) := by simp only [q11EdgeS005G001082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge10 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge9.trans hBridge8
  have hInt11 : (18826649640308147612512684368821992129565128350625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (81688244080809625110842900785165718102273367405187458833510430546962640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (181089644495449792055111775252963331919010721 : Int) * (13456955246096711012689 : Int) * (81688244080809625110842900785165718102273367405187458833510430546962640625 : Int) = (2436915241506831465232291468948942212796973222069263530558958038769 : Int) * 18826649640308147612512684368821992129565128350625 * 4338968730044980125094225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P04LogP2 * (q11EdgeS005G001082P04LogY ^ 2)) = N3.frac (2436915241506831465232291468948942212796973222069263530558958038769) (81688244080809625110842900785165718102273367405187458833510430546962640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81688244080809625110842900785165718102273367405187458833510430546962640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (81688244080809625110842900785165718102273367405187458833510430546962640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2436915241506831465232291468948942212796973222069263530558958038769 : Int) * 81688244080809625110842900785165718102273367405187458833510430546962640625 = (2436915241506831465232291468948942212796973222069263530558958038769 : Int) * 81688244080809625110842900785165718102273367405187458833510430546962640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P04LogP2 * (q11EdgeS005G001082P04LogY ^ 2)) = q11EdgeS005G001082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 2 q11EdgeS005G001082P04LogP2 q11EdgeS005G001082P04LogP3 q11EdgeS005G001082P04LogP2_exact hBridge19
theorem q11EdgeS005G001082P04LogP4_exact : (q11EdgeS005G001082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P04LogP4 := by
  have hBridge1 : q11EdgeS005G001082P04LogP4 = N3.frac (32793459343488389171738935968987778619235144733481434658372185452247138262324007312939841) (354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625) := by simp only [q11EdgeS005G001082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P04LogP3 = N3.frac (2436915241506831465232291468948942212796973222069263530558958038769) (81688244080809625110842900785165718102273367405187458833510430546962640625) := by simp only [q11EdgeS005G001082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge10 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge9.trans hBridge8
  have hInt11 : (81688244080809625110842900785165718102273367405187458833510430546962640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2436915241506831465232291468948942212796973222069263530558958038769 : Int) * (13456955246096711012689 : Int) * (354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625 : Int) = (32793459343488389171738935968987778619235144733481434658372185452247138262324007312939841 : Int) * 81688244080809625110842900785165718102273367405187458833510430546962640625 * 4338968730044980125094225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P04LogP3 * (q11EdgeS005G001082P04LogY ^ 2)) = N3.frac (32793459343488389171738935968987778619235144733481434658372185452247138262324007312939841) (354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32793459343488389171738935968987778619235144733481434658372185452247138262324007312939841 : Int) * 354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625 = (32793459343488389171738935968987778619235144733481434658372185452247138262324007312939841 : Int) * 354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P04LogP3 * (q11EdgeS005G001082P04LogY ^ 2)) = q11EdgeS005G001082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 3 q11EdgeS005G001082P04LogP3 q11EdgeS005G001082P04LogP4 q11EdgeS005G001082P04LogP3_exact hBridge19
theorem q11EdgeS005G001082P04LogP5_exact : (q11EdgeS005G001082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P04LogP5 := by
  have hBridge1 : q11EdgeS005G001082P04LogP5 = N3.frac (441300114750015283267406180545040395236695152997323036951382273392493766535025308553659711509226939756844642449) (1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625) := by simp only [q11EdgeS005G001082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P04LogP4 = N3.frac (32793459343488389171738935968987778619235144733481434658372185452247138262324007312939841) (354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625) := by simp only [q11EdgeS005G001082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge10 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge9.trans hBridge8
  have hInt11 : (354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32793459343488389171738935968987778619235144733481434658372185452247138262324007312939841 : Int) * (13456955246096711012689 : Int) * (1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625 : Int) = (441300114750015283267406180545040395236695152997323036951382273392493766535025308553659711509226939756844642449 : Int) * 354442736678914903876452532286529638172507607555346882305006999862625135813496374513930132937890625 * 4338968730044980125094225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P04LogP4 * (q11EdgeS005G001082P04LogY ^ 2)) = N3.frac (441300114750015283267406180545040395236695152997323036951382273392493766535025308553659711509226939756844642449) (1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (441300114750015283267406180545040395236695152997323036951382273392493766535025308553659711509226939756844642449 : Int) * 1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625 = (441300114750015283267406180545040395236695152997323036951382273392493766535025308553659711509226939756844642449 : Int) * 1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P04LogP4 * (q11EdgeS005G001082P04LogY ^ 2)) = q11EdgeS005G001082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 4 q11EdgeS005G001082P04LogP4 q11EdgeS005G001082P04LogP5 q11EdgeS005G001082P04LogP4_exact hBridge19
theorem q11EdgeS005G001082P04LogP6_exact : (q11EdgeS005G001082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P04LogP6 := by
  have hBridge1 : q11EdgeS005G001082P04LogP6 = N3.frac (5938555894288298725742743506221422534469166677429852466159504435490162355513959200416661963471407168962553401522469678244486907035361) (6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625) := by simp only [q11EdgeS005G001082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P04LogP5 = N3.frac (441300114750015283267406180545040395236695152997323036951382273392493766535025308553659711509226939756844642449) (1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625) := by simp only [q11EdgeS005G001082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge10 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge9.trans hBridge8
  have hInt11 : (1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (441300114750015283267406180545040395236695152997323036951382273392493766535025308553659711509226939756844642449 : Int) * (13456955246096711012689 : Int) * (6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625 : Int) = (5938555894288298725742743506221422534469166677429852466159504435490162355513959200416661963471407168962553401522469678244486907035361 : Int) * 1537915951041378696885440365024864076525298233665664285532510671341386822971649026983400693256960541544544254324900869140625 * 4338968730044980125094225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P04LogP5 * (q11EdgeS005G001082P04LogY ^ 2)) = N3.frac (5938555894288298725742743506221422534469166677429852466159504435490162355513959200416661963471407168962553401522469678244486907035361) (6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5938555894288298725742743506221422534469166677429852466159504435490162355513959200416661963471407168962553401522469678244486907035361 : Int) * 6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625 = (5938555894288298725742743506221422534469166677429852466159504435490162355513959200416661963471407168962553401522469678244486907035361 : Int) * 6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P04LogP5 * (q11EdgeS005G001082P04LogY ^ 2)) = q11EdgeS005G001082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04LogY ^ 2) 5 q11EdgeS005G001082P04LogP5 q11EdgeS005G001082P04LogP6 q11EdgeS005G001082P04LogP5_exact hBridge19
def q11EdgeS005G001082P04LogPositive : QI := ⟨((639532114023 : Rat) / 1099511627776), ((639532114025 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P04LogPositive_exact : logPos q11EdgeS005G001082P04LogArgument q11EdgeS005G001082P04LogK = q11EdgeS005G001082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082P04LogArgument q11EdgeS005G001082P04LogK q11EdgeS005G001082P04LogDown q11EdgeS005G001082P04LogUp q11EdgeS005G001082P04LogY q11EdgeS005G001082P04LogH0 q11EdgeS005G001082P04LogP6 q11EdgeS005G001082P04LogPositive
    q11EdgeS005G001082P04LogDown_exact q11EdgeS005G001082P04LogUp_exact q11EdgeS005G001082P04LogY_exact q11EdgeS005G001082P04LogH0_exact q11EdgeS005G001082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P04LogDown = N3.frac (983507510409) (1099511627776) := by simp only [q11EdgeS005G001082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P04LogUp = N3.frac (491753755205) (549755813888) := by simp only [q11EdgeS005G001082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P04LogY = N3.frac (-116004117367) (2083019138185) := by simp only [q11EdgeS005G001082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082P04LogH0 = N3.frac (1066879614250280642175771245954349649557263064732357051659347857494565342533981434949179920631946877658965327639680455474487612) (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125) := by simp only [q11EdgeS005G001082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P04LogP6 = N3.frac (5938555894288298725742743506221422534469166677429852466159504435490162355513959200416661963471407168962553401522469678244486907035361) (6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625) := by simp only [q11EdgeS005G001082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (983507510409 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2083019138185 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-116004117367 : Int) * 1 < (0 : Int) * 2083019138185 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G001082P04LogY) = N3.frac (116004117367) (2083019138185) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-116004117367) (2083019138185))
  have hInt18 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-116004117367 : Int) * (1066879614250280642175771245954349649557263064732357051659347857494565342533981434949179920631946877658965327639680455474487612 : Int) * (2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125 : Int) = (-123762427987949241327646297859432200671396064148506465863241070963479548559962539565643743193388110405659804067297100643238478616635557604 : Int) * 2083019138185 * 1065775754071675436941610172962230805032031675930305349874029895239581068319352775699496680427073655290369168247156302314453125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0) = N3.frac (-123762427987949241327646297859432200671396064148506465863241070963479548559962539565643743193388110405659804067297100643238478616635557604) (2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-123762427987949241327646297859432200671396064148506465863241070963479548559962539565643743193388110405659804067297100643238478616635557604 : Int) * (2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125 : Int) = (-247524855975898482655292595718864401342792128297012931726482141926959097119925079131287486386776220811319608134594201286476957233271115208 : Int) * 1 * 2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0)) = N3.frac (-247524855975898482655292595718864401342792128297012931726482141926959097119925079131287486386776220811319608134594201286476957233271115208) (2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13899922595874800511383339053183846170368601382925192397458286415684660157115361150558847718375311766139339406770016551089749654599370281294864577842037353515625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (116004117367 : Int) * (5938555894288298725742743506221422534469166677429852466159504435490162355513959200416661963471407168962553401522469678244486907035361 : Int) * (13899922595874800511383339053183846170368601382925192397458286415684660157115361150558847718375311766139339406770016551089749654599370281294864577842037353515625 : Int) = (688896934951509450315817761944286994378259814291258035393861548277157874062926502691983929712901783976977244418217649042772185684424835463214487 : Int) * 2083019138185 * 6672969221005928753736319360567789026556490722464135907426512215180019818573101119593661655186619010280939094217790532205594361726567739472900390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) = N3.frac (688896934951509450315817761944286994378259814291258035393861548277157874062926502691983929712901783976977244418217649042772185684424835463214487) (13899922595874800511383339053183846170368601382925192397458286415684660157115361150558847718375311766139339406770016551089749654599370281294864577842037353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2083019138185 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-116004117367 : Int) * (-116004117367 : Int) * (4338968730044980125094225 : Int) = (13456955246096711012689 : Int) * 2083019138185 * 2083019138185 := by decide +kernel
  have hBridge37 : (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) = N3.frac (13456955246096711012689) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G001082P04LogY ^ 2) = (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogY) := pow_two q11EdgeS005G001082P04LogY
  have hBridge39 : (q11EdgeS005G001082P04LogY ^ 2) = N3.frac (13456955246096711012689) (4338968730044980125094225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4338968730044980125094225 - (13456955246096711012689 : Int) * 1) * (4338968730044980125094225 : Int) = (4325511774798883414081536 : Int) * 1 * 4338968730044980125094225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2)) = N3.frac (4325511774798883414081536) (4338968730044980125094225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13899922595874800511383339053183846170368601382925192397458286415684660157115361150558847718375311766139339406770016551089749654599370281294864577842037353515625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4338968730044980125094225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (13856813127258059283796690212400396363354661977316031223519595077285645170782436360470190065776748817752483063023865885863335846760228151334987733401600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4325511774798883414081536 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (688896934951509450315817761944286994378259814291258035393861548277157874062926502691983929712901783976977244418217649042772185684424835463214487 : Int) * 4338968730044980125094225 * (13856813127258059283796690212400396363354661977316031223519595077285645170782436360470190065776748817752483063023865885863335846760228151334987733401600000000000 : Int) = (688896934951509450315817761944286994378259814291258035393861548277157874062926502691983929712901783976977244418217649042772185684424835463214487 : Int) * 13899922595874800511383339053183846170368601382925192397458286415684660157115361150558847718375311766139339406770016551089749654599370281294864577842037353515625 * (4325511774798883414081536 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2))) = N3.frac (688896934951509450315817761944286994378259814291258035393861548277157874062926502691983929712901783976977244418217649042772185684424835463214487) (13856813127258059283796690212400396363354661977316031223519595077285645170782436360470190065776748817752483063023865885863335846760228151334987733401600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (13856813127258059283796690212400396363354661977316031223519595077285645170782436360470190065776748817752483063023865885863335846760228151334987733401600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6928406563629029641898345106200198181677330988658015611759797538642822585391218180235095032888374408876241531511932942931667923380114075667493866700800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (688896934951509450315817761944286994378259814291258035393861548277157874062926502691983929712901783976977244418217649042772185684424835463214487 : Int) * (6928406563629029641898345106200198181677330988658015611759797538642822585391218180235095032888374408876241531511932942931667923380114075667493866700800000000000 : Int) = (688896934951509450315817761944286994378259814291258035393861548277157874062926502691983929712901783976977244418217649042772185684424835463214487 : Int) * 1 * 13856813127258059283796690212400396363354661977316031223519595077285645170782436360470190065776748817752483063023865885863335846760228151334987733401600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2)))) = N3.frac (688896934951509450315817761944286994378259814291258035393861548277157874062926502691983929712901783976977244418217649042772185684424835463214487) (6928406563629029641898345106200198181677330988658015611759797538642822585391218180235095032888374408876241531511932942931667923380114075667493866700800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G001082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G001082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G001082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((491753755205 : Int) * 1099511627776 - (983507510409 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G001082P04LogUp - q11EdgeS005G001082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (983507510409 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (983507510409 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (983507510409 : Int) = (1 : Int) * 1099511627776 * (983507510409 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P04LogUp - q11EdgeS005G001082P04LogDown) / q11EdgeS005G001082P04LogDown) = N3.frac (1) (983507510409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6928406563629029641898345106200198181677330988658015611759797538642822585391218180235095032888374408876241531511932942931667923380114075667493866700800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (320092383239661169455703543906449155993492691676000321263302646285298403445074279926861390519442897690082358755851301963443058060161270295838216641576960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-247524855975898482655292595718864401342792128297012931726482141926959097119925079131287486386776220811319608134594201286476957233271115208 : Int) * 6928406563629029641898345106200198181677330988658015611759797538642822585391218180235095032888374408876241531511932942931667923380114075667493866700800000000000 - (688896934951509450315817761944286994378259814291258035393861548277157874062926502691983929712901783976977244418217649042772185684424835463214487 : Int) * 2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125) * (320092383239661169455703543906449155993492691676000321263302646285298403445074279926861390519442897690082358755851301963443058060161270295838216641576960000000000 : Int) = (-35689055969304920125914033906233296411990564333245050035179628535402129755154780066358633898146376823483611592364101026634044391302547435716854189824943525895949 : Int) * 2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125 * 6928406563629029641898345106200198181677330988658015611759797538642822585391218180235095032888374408876241531511932942931667923380114075667493866700800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2))))) = N3.frac (-35689055969304920125914033906233296411990564333245050035179628535402129755154780066358633898146376823483611592364101026634044391302547435716854189824943525895949) (320092383239661169455703543906449155993492691676000321263302646285298403445074279926861390519442897690082358755851301963443058060161270295838216641576960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G001082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (320092383239661169455703543906449155993492691676000321263302646285298403445074279926861390519442897690082358755851301963443058060161270295838216641576960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-35689055969304920125914033906233296411990564333245050035179628535402129755154780066358633898146376823483611592364101026634044391302547435716854189824943525895949 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 320092383239661169455703543906449155993492691676000321263302646285298403445074279926861390519442897690082358755851301963443058060161270295838216641576960000000000) * (15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000 : Int) = (9090921728124009385398731975861431164374956582379824785479434493484440363908059674350789142064408023706338527760682537813150919474459481602483872472465741983307639356359 : Int) * 320092383239661169455703543906449155993492691676000321263302646285298403445074279926861390519442897690082358755851301963443058060161270295838216641576960000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2))))) + ((q11EdgeS005G001082P04LogK : Rat) * L2.lo)) = N3.frac (9090921728124009385398731975861431164374956582379824785479434493484440363908059674350789142064408023706338527760682537813150919474459481602483872472465741983307639356359) (15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6928406563629029641898345106200198181677330988658015611759797538642822585391218180235095032888374408876241531511932942931667923380114075667493866700800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-247524855975898482655292595718864401342792128297012931726482141926959097119925079131287486386776220811319608134594201286476957233271115208 : Int) * 6928406563629029641898345106200198181677330988658015611759797538642822585391218180235095032888374408876241531511932942931667923380114075667493866700800000000000 + (688896934951509450315817761944286994378259814291258035393861548277157874062926502691983929712901783976977244418217649042772185684424835463214487 : Int) * 2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125) * (1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000 : Int) = (-178445279846524282359186221933800436152146803405633847419863940115798296811738596284855352418687640420842530601196307769683300739958879417834484744850733624386751 : Int) * 2220031292744849873377146134650014800052881382915965858018496650694877991031019825194553185801471323184462550772686787924043469307080078125 * 6928406563629029641898345106200198181677330988658015611759797538642822585391218180235095032888374408876241531511932942931667923380114075667493866700800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2))))) = N3.frac (-178445279846524282359186221933800436152146803405633847419863940115798296811738596284855352418687640420842530601196307769683300739958879417834484744850733624386751) (1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (983507510409 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-178445279846524282359186221933800436152146803405633847419863940115798296811738596284855352418687640420842530601196307769683300739958879417834484744850733624386751 : Int) * 983507510409 + (1 : Int) * 1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000) * (1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000 : Int) = (-178445279844896982212253190291588667196902493906388090899724620397152191642190643363905863527681646988036142397376085778275440808791296794644078137183533624386751 : Int) * 1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000 * 983507510409 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2))))) + ((q11EdgeS005G001082P04LogUp - q11EdgeS005G001082P04LogDown) / q11EdgeS005G001082P04LogDown)) = N3.frac (-178445279844896982212253190291588667196902493906388090899724620397152191642190643363905863527681646988036142397376085778275440808791296794644078137183533624386751) (1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G001082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-178445279844896982212253190291588667196902493906388090899724620397152191642190643363905863527681646988036142397376085778275440808791296794644078137183533624386751 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000) * (15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000 : Int) = (9090921728139904096520972612148307343186761714014291631730811307334425312539893367703462950465537013247512575778667243314568819293802224705583560970922679059207884309561 : Int) * 1600461916198305847278517719532245779967463458380001606316513231426492017225371399634306952597214488450411793779256509817215290300806351479191083207884800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2))))) + ((q11EdgeS005G001082P04LogUp - q11EdgeS005G001082P04LogDown) / q11EdgeS005G001082P04LogDown)) + ((q11EdgeS005G001082P04LogK : Rat) * L2.hi)) = N3.frac (9090921728139904096520972612148307343186761714014291631730811307334425312539893367703462950465537013247512575778667243314568819293802224705583560970922679059207884309561) (15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (639532114023 : Int) * 15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000 ≤ (9090921728124009385398731975861431164374956582379824785479434493484440363908059674350789142064408023706338527760682537813150919474459481602483872472465741983307639356359 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (9090921728124009385398731975861431164374956582379824785479434493484440363908059674350789142064408023706338527760682537813150919474459481602483872472465741983307639356359 : Int) * 1099511627776 < ((639532114023 : Int)+1) * 15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2))))) + ((q11EdgeS005G001082P04LogK : Rat) * L2.lo))) = N3.frac (639532114023) 1099511627776 := root129_rdn_cert (639532114023 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((639532114025 : Int)-1) * 15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000 < (9090921728139904096520972612148307343186761714014291631730811307334425312539893367703462950465537013247512575778667243314568819293802224705583560970922679059207884309561 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (9090921728139904096520972612148307343186761714014291631730811307334425312539893367703462950465537013247512575778667243314568819293802224705583560970922679059207884309561 : Int) * 1099511627776 ≤ (639532114025 : Int) * 15629510900374080539829274604807087694994760335742203186684699525649336105716517574553778833957172738773552673625551853683743069343812026163975421952000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2))))) + ((q11EdgeS005G001082P04LogUp - q11EdgeS005G001082P04LogDown) / q11EdgeS005G001082P04LogDown)) + ((q11EdgeS005G001082P04LogK : Rat) * L2.hi))) = N3.frac (639532114025) 1099511627776 := root129_rup_cert (639532114025 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G001082P04LogPositive.lo = N3.frac (639532114023) (1099511627776) := by simp only [q11EdgeS005G001082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G001082P04LogPositive.hi = N3.frac (639532114025) (1099511627776) := by simp only [q11EdgeS005G001082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (639532114023 : Int) * 1099511627776 = (639532114023 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2))))) + ((q11EdgeS005G001082P04LogK : Rat) * L2.lo))) = q11EdgeS005G001082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (639532114025 : Int) * 1099511627776 = (639532114025 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G001082P04LogY * q11EdgeS005G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P04LogY) * q11EdgeS005G001082P04LogP6) / ((1 : Rat) - (q11EdgeS005G001082P04LogY ^ 2))))) + ((q11EdgeS005G001082P04LogUp - q11EdgeS005G001082P04LogDown) / q11EdgeS005G001082P04LogDown)) + ((q11EdgeS005G001082P04LogK : Rat) * L2.hi))) = q11EdgeS005G001082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G001082P04LogValue : QI := ⟨((639532114023 : Rat) / 1099511627776), ((639532114025 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P04LogValue_exact : logI q11EdgeS005G001082P04LogArgument = q11EdgeS005G001082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082P04LogArgument q11EdgeS005G001082P04LogK q11EdgeS005G001082P04LogPositive q11EdgeS005G001082P04LogValue q11EdgeS005G001082P04LogK_exact q11EdgeS005G001082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P04LogArgument = N3.frac (103663895051832437625193883417436623273423081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (103663895051832437625193883417436623273423081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P04LogPositive.lo = N3.frac (639532114023) (1099511627776) := by simp only [q11EdgeS005G001082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082P04LogPositive.hi = N3.frac (639532114025) (1099511627776) := by simp only [q11EdgeS005G001082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082P04LogValue.lo = N3.frac (639532114023) (1099511627776) := by simp only [q11EdgeS005G001082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082P04LogValue.hi = N3.frac (639532114025) (1099511627776) := by simp only [q11EdgeS005G001082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (639532114023 : Int) * 1099511627776 = (639532114023 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P04LogPositive.lo = q11EdgeS005G001082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (639532114025 : Int) * 1099511627776 = (639532114025 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082P04LogPositive.hi = q11EdgeS005G001082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082P04AtanMagnitude : Rat := ((5930503140621751601491 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082P04AtanReduced : Rat := ((5930503140621751601491 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082P04AtanRatio : Rat := ((-1106141778062993594036 : Rat) / 50895715209265254804473)
def q11EdgeS005G001082P04AtanDown : Rat := ((-5974057649 : Rat) / 274877906944)
def q11EdgeS005G001082P04AtanUp : Rat := ((-23896230595 : Rat) / 1099511627776)
def q11EdgeS005G001082P04AtanIndex : Nat := 3
theorem q11EdgeS005G001082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082P04AtanArgument = q11EdgeS005G001082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082P04AtanArgument = N3.frac (5930503140621751601491) (8276051446850000000000) := by simp only [q11EdgeS005G001082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (5930503140621751601491 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P04AtanMagnitude = N3.frac (5930503140621751601491) (8276051446850000000000) := by simp only [q11EdgeS005G001082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5930503140621751601491 : Int) * 8276051446850000000000 = (5930503140621751601491 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P04AtanArgument = q11EdgeS005G001082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082P04AtanMagnitude = q11EdgeS005G001082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G001082P04AtanMagnitude = N3.frac (5930503140621751601491) (8276051446850000000000) := by simp only [q11EdgeS005G001082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (5930503140621751601491 : Int) * 1 ≤ (1 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G001082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P04AtanReduced = N3.frac (5930503140621751601491) (8276051446850000000000) := by simp only [q11EdgeS005G001082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5930503140621751601491 : Int) * 8276051446850000000000 = (5930503140621751601491 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P04AtanMagnitude = q11EdgeS005G001082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P04AtanIndex_exact : atIdx q11EdgeS005G001082P04AtanReduced = q11EdgeS005G001082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G001082P04AtanReduced = N3.frac (5930503140621751601491) (8276051446850000000000) := by simp only [q11EdgeS005G001082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 8276051446850000000000 ≤ (5930503140621751601491 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 8276051446850000000000 ≤ (5930503140621751601491 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 8276051446850000000000 ≤ (5930503140621751601491 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G001082P04AtanIndex]
theorem q11EdgeS005G001082P04AtanRatio_exact : (q11EdgeS005G001082P04AtanReduced - (q11EdgeS005G001082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082P04AtanReduced * ((q11EdgeS005G001082P04AtanIndex : Rat) / 4)) = q11EdgeS005G001082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G001082P04AtanReduced = N3.frac (5930503140621751601491) (8276051446850000000000) := by simp only [q11EdgeS005G001082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G001082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G001082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G001082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((5930503140621751601491 : Int) * 4 - (3 : Int) * 8276051446850000000000) * (8276051446850000000000 : Int) = (-276535444515748398509 : Int) * 8276051446850000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082P04AtanReduced - ((q11EdgeS005G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-276535444515748398509) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5930503140621751601491 : Int) * (3 : Int) * (33104205787400000000000 : Int) = (17791509421865254804473 : Int) * 8276051446850000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P04AtanReduced * ((q11EdgeS005G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (17791509421865254804473) (33104205787400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 33104205787400000000000 + (17791509421865254804473 : Int) * 1) * (33104205787400000000000 : Int) = (50895715209265254804473 : Int) * 1 * 33104205787400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082P04AtanReduced * ((q11EdgeS005G001082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (50895715209265254804473) (33104205787400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50895715209265254804473 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50895715209265254804473 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-276535444515748398509 : Int) * 33104205787400000000000 * (50895715209265254804473 : Int) = (-1106141778062993594036 : Int) * 8276051446850000000000 * (50895715209265254804473 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082P04AtanReduced - ((q11EdgeS005G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P04AtanReduced * ((q11EdgeS005G001082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1106141778062993594036) (50895715209265254804473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082P04AtanRatio = N3.frac (-1106141778062993594036) (50895715209265254804473) := by simp only [q11EdgeS005G001082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (50895715209265254804473 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (50895715209265254804473 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1106141778062993594036 : Int) * 50895715209265254804473 = (-1106141778062993594036 : Int) * 50895715209265254804473 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082P04AtanReduced - ((q11EdgeS005G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P04AtanReduced * ((q11EdgeS005G001082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082P04AtanDown_exact : rdn q11EdgeS005G001082P04AtanRatio = q11EdgeS005G001082P04AtanDown := by
  have hBridge1 : q11EdgeS005G001082P04AtanRatio = N3.frac (-1106141778062993594036) (50895715209265254804473) := by simp only [q11EdgeS005G001082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (50895715209265254804473 : Nat) := by decide +kernel
  have hInt3 : (-23896230596 : Int) * 50895715209265254804473 ≤ (-1106141778062993594036 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1106141778062993594036 : Int) * 1099511627776 < ((-23896230596 : Int)+1) * 50895715209265254804473 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082P04AtanRatio) = N3.frac (-23896230596) 1099511627776 := root129_rdn_cert (-23896230596 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-23896230596 : Int) * 274877906944 = (-5974057649 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082P04AtanRatio) = q11EdgeS005G001082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082P04AtanUp_exact : rup q11EdgeS005G001082P04AtanRatio = q11EdgeS005G001082P04AtanUp := by
  have hBridge1 : q11EdgeS005G001082P04AtanRatio = N3.frac (-1106141778062993594036) (50895715209265254804473) := by simp only [q11EdgeS005G001082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (50895715209265254804473 : Nat) := by decide +kernel
  have hInt3 : ((-23896230595 : Int)-1) * 50895715209265254804473 < (-1106141778062993594036 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1106141778062993594036 : Int) * 1099511627776 ≤ (-23896230595 : Int) * 50895715209265254804473 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082P04AtanRatio) = N3.frac (-23896230595) 1099511627776 := root129_rup_cert (-23896230595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P04AtanUp = N3.frac (-23896230595) (1099511627776) := by simp only [q11EdgeS005G001082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-23896230595 : Int) * 1099511627776 = (-23896230595 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082P04AtanRatio) = q11EdgeS005G001082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082P04AtanH0 : Rat := ((1218807691703764309292942302160363927910076569463392629614080408439160694003235479879372473960766426732360779505149299 : Rat) / (495 * 2 ^ 380))
def q11EdgeS005G001082P04AtanH1 : Rat := ((5376251393088160619943251355377638243207690298121131405528683961027393634740083719390765896621 : Rat) / (495 * 2 ^ 304))
def q11EdgeS005G001082P04AtanH2 : Rat := ((42690152758250117509632049150770759705421180402838226686650911156199219 : Rat) / (495 * 2 ^ 228))
def q11EdgeS005G001082P04AtanH3 : Rat := ((564982527420159572185163215080844323525953818495 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G001082P04AtanH4 : Rat := ((830815296701915378945687 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G001082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P04AtanP1 : Rat := ((35689364793575407201 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G001082P04AtanP2 : Rat := ((1273730759368899767851347242232962654401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G001082P04AtanP3 : Rat := ((45458641719914480124975808666435633562795213934899409741601 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G001082P04AtanP4 : Rat := ((1622390047362474043736527682764674641534137933432131639814852622429559764668801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G001082P04AtanP5 : Rat := ((57902070237785418561989871871273039031066995246199333255173665411750656893359774518773486475436001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G001082P04AtanP6 : Rat := ((2066488107019549323682679533318561064449275105059634863115364963683321440207983050185652489100125847219954777590043201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G001082P04AtanH6_exact : hsum (-q11EdgeS005G001082P04AtanDown ^ 2) 6 0 = q11EdgeS005G001082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge8 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (-35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082P04AtanH5_exact : hsum (-q11EdgeS005G001082P04AtanDown ^ 2) 5 1 = q11EdgeS005G001082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge8 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (-35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-35689364793575407201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH6)) = q11EdgeS005G001082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P04AtanDown ^ 2) 5 0 q11EdgeS005G001082P04AtanH6 q11EdgeS005G001082P04AtanH5 q11EdgeS005G001082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e2272b069114a27f : q11EdgeS005G001082P04AtanH4 = N3.frac (830815296701915378945687) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanH4_exact : hsum (-q11EdgeS005G001082P04AtanDown ^ 2) 4 2 = q11EdgeS005G001082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge8 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (-35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P04AtanH4 = N3.frac (830815296701915378945687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e2272b069114a27f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35689364793575407201 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-35689364793575407201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH5) = N3.frac (-35689364793575407201) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-35689364793575407201 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830815296701915378945687 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH5)) = N3.frac (830815296701915378945687) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830815296701915378945687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830815296701915378945687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH5)) = q11EdgeS005G001082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P04AtanDown ^ 2) 4 1 q11EdgeS005G001082P04AtanH5 q11EdgeS005G001082P04AtanH4 q11EdgeS005G001082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87e456c109c26f4c : q11EdgeS005G001082P04AtanH3 = N3.frac (564982527420159572185163215080844323525953818495) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanH3_exact : hsum (-q11EdgeS005G001082P04AtanDown ^ 2) 3 3 = q11EdgeS005G001082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge8 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (-35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P04AtanH3 = N3.frac (564982527420159572185163215080844323525953818495) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_87e456c109c26f4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P04AtanH4 = N3.frac (830815296701915378945687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e2272b069114a27f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-35689364793575407201 : Int) * (830815296701915378945687 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-29651270200077244845432688736535783087692087 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH4) = N3.frac (-29651270200077244845432688736535783087692087) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-29651270200077244845432688736535783087692087 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564982527420159572185163215080844323525953818495 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH4)) = N3.frac (564982527420159572185163215080844323525953818495) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564982527420159572185163215080844323525953818495 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564982527420159572185163215080844323525953818495 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH4)) = q11EdgeS005G001082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P04AtanDown ^ 2) 3 2 q11EdgeS005G001082P04AtanH4 q11EdgeS005G001082P04AtanH3 q11EdgeS005G001082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_03ea1ee9edf5fda8 : q11EdgeS005G001082P04AtanH2 = N3.frac (42690152758250117509632049150770759705421180402838226686650911156199219) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanH2_exact : hsum (-q11EdgeS005G001082P04AtanDown ^ 2) 2 4 = q11EdgeS005G001082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge8 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (-35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P04AtanH2 = N3.frac (42690152758250117509632049150770759705421180402838226686650911156199219) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_03ea1ee9edf5fda8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P04AtanH3 = N3.frac (564982527420159572185163215080844323525953818495) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_87e456c109c26f4c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-35689364793575407201 : Int) * (564982527420159572185163215080844323525953818495 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-2880552503299185024100549413667056324011272493208024683441495711785 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH3) = N3.frac (-2880552503299185024100549413667056324011272493208024683441495711785) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-2880552503299185024100549413667056324011272493208024683441495711785 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42690152758250117509632049150770759705421180402838226686650911156199219 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH3)) = N3.frac (42690152758250117509632049150770759705421180402838226686650911156199219) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42690152758250117509632049150770759705421180402838226686650911156199219 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42690152758250117509632049150770759705421180402838226686650911156199219 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH3)) = q11EdgeS005G001082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P04AtanDown ^ 2) 2 3 q11EdgeS005G001082P04AtanH3 q11EdgeS005G001082P04AtanH2 q11EdgeS005G001082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6f9e453e9b3cf52a : q11EdgeS005G001082P04AtanH1 = N3.frac (5376251393088160619943251355377638243207690298121131405528683961027393634740083719390765896621) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanH1_exact : hsum (-q11EdgeS005G001082P04AtanDown ^ 2) 1 5 = q11EdgeS005G001082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge8 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (-35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P04AtanH1 = N3.frac (5376251393088160619943251355377638243207690298121131405528683961027393634740083719390765896621) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6f9e453e9b3cf52a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P04AtanH2 = N3.frac (42690152758250117509632049150770759705421180402838226686650911156199219) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_03ea1ee9edf5fda8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-35689364793575407201 : Int) * (42690152758250117509632049150770759705421180402838226686650911156199219 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-1523584434882647805445262023120101968186261156940296150726825268172996635125184933403176019 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH2) = N3.frac (-1523584434882647805445262023120101968186261156940296150726825268172996635125184933403176019) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-1523584434882647805445262023120101968186261156940296150726825268172996635125184933403176019 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5376251393088160619943251355377638243207690298121131405528683961027393634740083719390765896621 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH2)) = N3.frac (5376251393088160619943251355377638243207690298121131405528683961027393634740083719390765896621) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5376251393088160619943251355377638243207690298121131405528683961027393634740083719390765896621 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5376251393088160619943251355377638243207690298121131405528683961027393634740083719390765896621 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH2)) = q11EdgeS005G001082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P04AtanDown ^ 2) 1 4 q11EdgeS005G001082P04AtanH2 q11EdgeS005G001082P04AtanH1 q11EdgeS005G001082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b9705535e89468c7 : q11EdgeS005G001082P04AtanH0 = N3.frac (1218807691703764309292942302160363927910076569463392629614080408439160694003235479879372473960766426732360779505149299) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanH0_exact : hsum (-q11EdgeS005G001082P04AtanDown ^ 2) 0 6 = q11EdgeS005G001082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge8 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (-35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P04AtanH0 = N3.frac (1218807691703764309292942302160363927910076569463392629614080408439160694003235479879372473960766426732360779505149299) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b9705535e89468c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P04AtanH1 = N3.frac (5376251393088160619943251355377638243207690298121131405528683961027393634740083719390765896621) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6f9e453e9b3cf52a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-35689364793575407201 : Int) * (5376251393088160619943251355377638243207690298121131405528683961027393634740083719390765896621 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-191874997189891336940500937829124184577864216632126675569918754691323302459473411256388299735650905094273944967821 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH1) = N3.frac (-191874997189891336940500937829124184577864216632126675569918754691323302459473411256388299735650905094273944967821) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-191874997189891336940500937829124184577864216632126675569918754691323302459473411256388299735650905094273944967821 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218807691703764309292942302160363927910076569463392629614080408439160694003235479879372473960766426732360779505149299 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH1)) = N3.frac (1218807691703764309292942302160363927910076569463392629614080408439160694003235479879372473960766426732360779505149299) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218807691703764309292942302160363927910076569463392629614080408439160694003235479879372473960766426732360779505149299 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218807691703764309292942302160363927910076569463392629614080408439160694003235479879372473960766426732360779505149299 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P04AtanDown ^ 2)) * q11EdgeS005G001082P04AtanH1)) = q11EdgeS005G001082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P04AtanDown ^ 2) 0 5 q11EdgeS005G001082P04AtanH1 q11EdgeS005G001082P04AtanH0 q11EdgeS005G001082P04AtanH1_exact hBridge33
theorem q11EdgeS005G001082P04AtanP0_exact : (q11EdgeS005G001082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G001082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a00ba15254c47723 : q11EdgeS005G001082P04AtanP1 = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanP1_exact : (q11EdgeS005G001082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G001082P04AtanP1 = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a00ba15254c47723
  have hBridge2 : q11EdgeS005G001082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge10 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (35689364793575407201 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P04AtanP0 * (q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35689364793575407201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (35689364793575407201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P04AtanP0 * (q11EdgeS005G001082P04AtanDown ^ 2)) = q11EdgeS005G001082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04AtanDown ^ 2) 0 q11EdgeS005G001082P04AtanP0 q11EdgeS005G001082P04AtanP1 q11EdgeS005G001082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2e3f672407c3a197 : q11EdgeS005G001082P04AtanP2 = N3.frac (1273730759368899767851347242232962654401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanP2_exact : (q11EdgeS005G001082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G001082P04AtanP2 = N3.frac (1273730759368899767851347242232962654401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e3f672407c3a197
  have hBridge2 : q11EdgeS005G001082P04AtanP1 = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a00ba15254c47723
  have hBridge3 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge10 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35689364793575407201 : Int) * (35689364793575407201 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1273730759368899767851347242232962654401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P04AtanP1 * (q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (1273730759368899767851347242232962654401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1273730759368899767851347242232962654401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1273730759368899767851347242232962654401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P04AtanP1 * (q11EdgeS005G001082P04AtanDown ^ 2)) = q11EdgeS005G001082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04AtanDown ^ 2) 1 q11EdgeS005G001082P04AtanP1 q11EdgeS005G001082P04AtanP2 q11EdgeS005G001082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0ea408205985e7aa : q11EdgeS005G001082P04AtanP3 = N3.frac (45458641719914480124975808666435633562795213934899409741601) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanP3_exact : (q11EdgeS005G001082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G001082P04AtanP3 = N3.frac (45458641719914480124975808666435633562795213934899409741601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0ea408205985e7aa
  have hBridge2 : q11EdgeS005G001082P04AtanP2 = N3.frac (1273730759368899767851347242232962654401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e3f672407c3a197
  have hBridge3 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge10 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1273730759368899767851347242232962654401 : Int) * (35689364793575407201 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (45458641719914480124975808666435633562795213934899409741601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P04AtanP2 * (q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (45458641719914480124975808666435633562795213934899409741601) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45458641719914480124975808666435633562795213934899409741601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (45458641719914480124975808666435633562795213934899409741601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P04AtanP2 * (q11EdgeS005G001082P04AtanDown ^ 2)) = q11EdgeS005G001082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04AtanDown ^ 2) 2 q11EdgeS005G001082P04AtanP2 q11EdgeS005G001082P04AtanP3 q11EdgeS005G001082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a5b3a654b7dd441e : q11EdgeS005G001082P04AtanP4 = N3.frac (1622390047362474043736527682764674641534137933432131639814852622429559764668801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanP4_exact : (q11EdgeS005G001082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G001082P04AtanP4 = N3.frac (1622390047362474043736527682764674641534137933432131639814852622429559764668801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a5b3a654b7dd441e
  have hBridge2 : q11EdgeS005G001082P04AtanP3 = N3.frac (45458641719914480124975808666435633562795213934899409741601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0ea408205985e7aa
  have hBridge3 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge10 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45458641719914480124975808666435633562795213934899409741601 : Int) * (35689364793575407201 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1622390047362474043736527682764674641534137933432131639814852622429559764668801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P04AtanP3 * (q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (1622390047362474043736527682764674641534137933432131639814852622429559764668801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1622390047362474043736527682764674641534137933432131639814852622429559764668801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1622390047362474043736527682764674641534137933432131639814852622429559764668801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P04AtanP3 * (q11EdgeS005G001082P04AtanDown ^ 2)) = q11EdgeS005G001082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04AtanDown ^ 2) 3 q11EdgeS005G001082P04AtanP3 q11EdgeS005G001082P04AtanP4 q11EdgeS005G001082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a0074111bf1d72bd : q11EdgeS005G001082P04AtanP5 = N3.frac (57902070237785418561989871871273039031066995246199333255173665411750656893359774518773486475436001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanP5_exact : (q11EdgeS005G001082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G001082P04AtanP5 = N3.frac (57902070237785418561989871871273039031066995246199333255173665411750656893359774518773486475436001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a0074111bf1d72bd
  have hBridge2 : q11EdgeS005G001082P04AtanP4 = N3.frac (1622390047362474043736527682764674641534137933432131639814852622429559764668801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a5b3a654b7dd441e
  have hBridge3 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge10 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1622390047362474043736527682764674641534137933432131639814852622429559764668801 : Int) * (35689364793575407201 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (57902070237785418561989871871273039031066995246199333255173665411750656893359774518773486475436001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P04AtanP4 * (q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (57902070237785418561989871871273039031066995246199333255173665411750656893359774518773486475436001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57902070237785418561989871871273039031066995246199333255173665411750656893359774518773486475436001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (57902070237785418561989871871273039031066995246199333255173665411750656893359774518773486475436001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P04AtanP4 * (q11EdgeS005G001082P04AtanDown ^ 2)) = q11EdgeS005G001082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04AtanDown ^ 2) 4 q11EdgeS005G001082P04AtanP4 q11EdgeS005G001082P04AtanP5 q11EdgeS005G001082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d82188353bd85e3b : q11EdgeS005G001082P04AtanP6 = N3.frac (2066488107019549323682679533318561064449275105059634863115364963683321440207983050185652489100125847219954777590043201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanP6_exact : (q11EdgeS005G001082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G001082P04AtanP6 = N3.frac (2066488107019549323682679533318561064449275105059634863115364963683321440207983050185652489100125847219954777590043201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d82188353bd85e3b
  have hBridge2 : q11EdgeS005G001082P04AtanP5 = N3.frac (57902070237785418561989871871273039031066995246199333255173665411750656893359774518773486475436001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a0074111bf1d72bd
  have hBridge3 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5974057649 : Int) * (-5974057649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35689364793575407201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P04AtanDown ^ 2) = (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanDown) := pow_two q11EdgeS005G001082P04AtanDown
  have hBridge10 : (q11EdgeS005G001082P04AtanDown ^ 2) = N3.frac (35689364793575407201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57902070237785418561989871871273039031066995246199333255173665411750656893359774518773486475436001 : Int) * (35689364793575407201 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2066488107019549323682679533318561064449275105059634863115364963683321440207983050185652489100125847219954777590043201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P04AtanP5 * (q11EdgeS005G001082P04AtanDown ^ 2)) = N3.frac (2066488107019549323682679533318561064449275105059634863115364963683321440207983050185652489100125847219954777590043201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2066488107019549323682679533318561064449275105059634863115364963683321440207983050185652489100125847219954777590043201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2066488107019549323682679533318561064449275105059634863115364963683321440207983050185652489100125847219954777590043201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P04AtanP5 * (q11EdgeS005G001082P04AtanDown ^ 2)) = q11EdgeS005G001082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P04AtanDown ^ 2) 5 q11EdgeS005G001082P04AtanP5 q11EdgeS005G001082P04AtanP6 q11EdgeS005G001082P04AtanP5_exact hBridge19
def q11EdgeS005G001082P04AtanSeries : QI := ⟨((-7152001852452880017166193717749463828074142003884205416863359922645126068472409735775343806476506996838029007827916180291714475285965715144511882023423 : Rat) / (6435 * 2 ^ 494)), ((-7152001852153538756940069110054145718496163720826312633797955546524049222489265251468310241606884279193166912346032892408387306103567892352320472591873 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS005G001082P04AtanShifted : QI := ⟨((19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833 : Rat) / (613689422607421875 * 2 ^ 494)), ((19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS005G001082P04AtanPositive : QI := ⟨((19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833 : Rat) / (613689422607421875 * 2 ^ 494)), ((19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS005G001082P04AtanValue : QI := ⟨((683644482363 : Rat) / 1099511627776), ((683644482365 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_76cb5afefc17506f : q11EdgeS005G001082P04AtanSeries.lo = N3.frac (-7152001852452880017166193717749463828074142003884205416863359922645126068472409735775343806476506996838029007827916180291714475285965715144511882023423) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a00099e4eab8c48 : q11EdgeS005G001082P04AtanSeries.hi = N3.frac (-7152001852153538756940069110054145718496163720826312633797955546524049222489265251468310241606884279193166912346032892408387306103567892352320472591873) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanSeries_exact : atser q11EdgeS005G001082P04AtanRatio = q11EdgeS005G001082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082P04AtanRatio q11EdgeS005G001082P04AtanDown q11EdgeS005G001082P04AtanUp q11EdgeS005G001082P04AtanH0 q11EdgeS005G001082P04AtanP6 q11EdgeS005G001082P04AtanSeries
    q11EdgeS005G001082P04AtanDown_exact q11EdgeS005G001082P04AtanUp_exact q11EdgeS005G001082P04AtanH0_exact q11EdgeS005G001082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P04AtanDown = N3.frac (-5974057649) (274877906944) := by simp only [q11EdgeS005G001082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P04AtanUp = N3.frac (-23896230595) (1099511627776) := by simp only [q11EdgeS005G001082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P04AtanH0 = N3.frac (1218807691703764309292942302160363927910076569463392629614080408439160694003235479879372473960766426732360779505149299) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b9705535e89468c7
  have hBridge7 : q11EdgeS005G001082P04AtanP6 = N3.frac (2066488107019549323682679533318561064449275105059634863115364963683321440207983050185652489100125847219954777590043201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d82188353bd85e3b
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-5974057649 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-5974057649 : Int) * (1218807691703764309292942302160363927910076569463392629614080408439160694003235479879372473960766426732360779505149299 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-7281227413282907014024703741936791348154877513978460564436220982137012095150177349321550725385369997522857990630339604577938051 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanH0) = N3.frac (-7281227413282907014024703741936791348154877513978460564436220982137012095150177349321550725385369997522857990630339604577938051) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G001082P04AtanDown) = N3.frac (5974057649) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5974057649) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5974057649 : Int) * (2066488107019549323682679533318561064449275105059634863115364963683321440207983050185652489100125847219954777590043201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (12345319082307669229679288514837500080746773913886790255141414030718953663600197291823948122564495944446976224495891371174494449 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G001082P04AtanDown) * q11EdgeS005G001082P04AtanP6) = N3.frac (12345319082307669229679288514837500080746773913886790255141414030718953663600197291823948122564495944446976224495891371174494449) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12345319082307669229679288514837500080746773913886790255141414030718953663600197291823948122564495944446976224495891371174494449 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (12345319082307669229679288514837500080746773913886790255141414030718953663600197291823948122564495944446976224495891371174494449 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G001082P04AtanDown) * q11EdgeS005G001082P04AtanP6) / (13 : Rat)) = N3.frac (12345319082307669229679288514837500080746773913886790255141414030718953663600197291823948122564495944446976224495891371174494449) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-7281227413282907014024703741936791348154877513978460564436220982137012095150177349321550725385369997522857990630339604577938051 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (12345319082307669229679288514837500080746773913886790255141414030718953663600197291823948122564495944446976224495891371174494449 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-7152001852452880017166193717749463828074142003884205416863359922645126068472409735775343806476506996838029007827916180291714475285965715144511882023423 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanH0) - (((-q11EdgeS005G001082P04AtanDown) * q11EdgeS005G001082P04AtanP6) / (13 : Rat))) = N3.frac (-7152001852452880017166193717749463828074142003884205416863359922645126068472409735775343806476506996838029007827916180291714475285965715144511882023423) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-7281227413282907014024703741936791348154877513978460564436220982137012095150177349321550725385369997522857990630339604577938051 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (12345319082307669229679288514837500080746773913886790255141414030718953663600197291823948122564495944446976224495891371174494449 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-7152001852452880017153971851857979235536759508254516291783420616470378146119819735884932042349542801519123299186577329306711968823714782687049132518913 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanH0) + (((-q11EdgeS005G001082P04AtanDown) * q11EdgeS005G001082P04AtanP6) / (13 : Rat))) = N3.frac (-7152001852452880017153971851857979235536759508254516291783420616470378146119819735884932042349542801519123299186577329306711968823714782687049132518913) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-23896230595 : Int) * 274877906944 - (-5974057649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G001082P04AtanUp - q11EdgeS005G001082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-7152001852452880017153971851857979235536759508254516291783420616470378146119819735884932042349542801519123299186577329306711968823714782687049132518913 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-7152001852153538756940069110054145718496163720826312633797955546524049222489265251468310241606884279193166912346032892408387306103567892352320472591873 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanH0) + (((-q11EdgeS005G001082P04AtanDown) * q11EdgeS005G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P04AtanUp - q11EdgeS005G001082P04AtanDown)) = N3.frac (-7152001852153538756940069110054145718496163720826312633797955546524049222489265251468310241606884279193166912346032892408387306103567892352320472591873) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G001082P04AtanSeries.lo = N3.frac (-7152001852452880017166193717749463828074142003884205416863359922645126068472409735775343806476506996838029007827916180291714475285965715144511882023423) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_76cb5afefc17506f
  have hBridge53 : q11EdgeS005G001082P04AtanSeries.hi = N3.frac (-7152001852153538756940069110054145718496163720826312633797955546524049222489265251468310241606884279193166912346032892408387306103567892352320472591873) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a00099e4eab8c48
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-7152001852452880017166193717749463828074142003884205416863359922645126068472409735775343806476506996838029007827916180291714475285965715144511882023423 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-7152001852452880017166193717749463828074142003884205416863359922645126068472409735775343806476506996838029007827916180291714475285965715144511882023423 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanH0) - (((-q11EdgeS005G001082P04AtanDown) * q11EdgeS005G001082P04AtanP6) / (13 : Rat))) = q11EdgeS005G001082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-7152001852153538756940069110054145718496163720826312633797955546524049222489265251468310241606884279193166912346032892408387306103567892352320472591873 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-7152001852153538756940069110054145718496163720826312633797955546524049222489265251468310241606884279193166912346032892408387306103567892352320472591873 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G001082P04AtanDown * q11EdgeS005G001082P04AtanH0) + (((-q11EdgeS005G001082P04AtanDown) * q11EdgeS005G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P04AtanUp - q11EdgeS005G001082P04AtanDown)) = q11EdgeS005G001082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e36e50ad01dc5a3c : q11EdgeS005G001082P04AtanShifted.lo = N3.frac (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_579745f9c47e9d84 : q11EdgeS005G001082P04AtanShifted.hi = N3.frac (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanShifted_exact : atanS q11EdgeS005G001082P04AtanReduced = q11EdgeS005G001082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082P04AtanReduced q11EdgeS005G001082P04AtanRatio q11EdgeS005G001082P04AtanIndex q11EdgeS005G001082P04AtanSeries q11EdgeS005G001082P04AtanShifted
    q11EdgeS005G001082P04AtanIndex_exact q11EdgeS005G001082P04AtanRatio_exact q11EdgeS005G001082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P04AtanSeries.lo = N3.frac (-7152001852452880017166193717749463828074142003884205416863359922645126068472409735775343806476506996838029007827916180291714475285965715144511882023423) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_76cb5afefc17506f
  have hBridge9 : q11EdgeS005G001082P04AtanSeries.hi = N3.frac (-7152001852153538756940069110054145718496163720826312633797955546524049222489265251468310241606884279193166912346032892408387306103567892352320472591873) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a00099e4eab8c48
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-7152001852452880017166193717749463828074142003884205416863359922645126068472409735775343806476506996838029007827916180291714475285965715144511882023423 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G001082P04AtanSeries.lo) = N3.frac (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-7152001852153538756940069110054145718496163720826312633797955546524049222489265251468310241606884279193166912346032892408387306103567892352320472591873 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G001082P04AtanSeries.hi) = N3.frac (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082P04AtanShifted.lo = N3.frac (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e36e50ad01dc5a3c
  have hBridge21 : q11EdgeS005G001082P04AtanShifted.hi = N3.frac (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_579745f9c47e9d84
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G001082P04AtanSeries.lo) = q11EdgeS005G001082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G001082P04AtanSeries.hi) = q11EdgeS005G001082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_22fd87420ebc7813 : q11EdgeS005G001082P04AtanPositive.lo = N3.frac (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_500b88323533a591 : q11EdgeS005G001082P04AtanPositive.hi = N3.frac (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P04AtanPositive_exact : atanP q11EdgeS005G001082P04AtanMagnitude = q11EdgeS005G001082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082P04AtanMagnitude q11EdgeS005G001082P04AtanReduced q11EdgeS005G001082P04AtanShifted q11EdgeS005G001082P04AtanPositive
    q11EdgeS005G001082P04AtanReduced_exact q11EdgeS005G001082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P04AtanMagnitude = N3.frac (5930503140621751601491) (8276051446850000000000) := by simp only [q11EdgeS005G001082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (5930503140621751601491 : Int) * 1 ≤ (1 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G001082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P04AtanShifted.lo = N3.frac (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e36e50ad01dc5a3c
  have hBridge10 : q11EdgeS005G001082P04AtanShifted.hi = N3.frac (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_579745f9c47e9d84
  have hBridge11 : q11EdgeS005G001082P04AtanPositive.lo = N3.frac (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22fd87420ebc7813
  have hBridge12 : q11EdgeS005G001082P04AtanPositive.hi = N3.frac (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_500b88323533a591
  have hInt13 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G001082P04AtanShifted.lo = q11EdgeS005G001082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G001082P04AtanShifted.hi = q11EdgeS005G001082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G001082P04AtanValue_exact : atanI q11EdgeS005G001082P04AtanArgument = q11EdgeS005G001082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082P04AtanArgument q11EdgeS005G001082P04AtanMagnitude q11EdgeS005G001082P04AtanPositive q11EdgeS005G001082P04AtanValue
    q11EdgeS005G001082P04AtanMagnitude_exact q11EdgeS005G001082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P04AtanArgument = N3.frac (5930503140621751601491) (8276051446850000000000) := by simp only [q11EdgeS005G001082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (5930503140621751601491 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P04AtanPositive.lo = N3.frac (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22fd87420ebc7813
  have hBridge10 : q11EdgeS005G001082P04AtanPositive.hi = N3.frac (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_500b88323533a591
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (683644482363 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6168522846307462337372211202681729428292738464934333096056238548968452278194653556955357220525591401299135021131577819808597754553986733604197370498149584343985553408 rfl
  have hInt13 : (19516277398002667827090748948384653364828061843415212166892165740829672892935723560646129425510116795920478989464202963192544473692523661605818621349890341045918966833 : Int) * 1099511627776 < ((683644482363 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25219683280697865801597442193754247411538869422642369022347941193514777626969708576598033050120613027471937325378190333835476813408857197561392133501850415656014446591 rfl
  have hBridge14 : (rdn q11EdgeS005G001082P04AtanPositive.lo) = N3.frac (683644482363) 1099511627776 := root129_rdn_cert (683644482363 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((683644482365 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6168522882100715473947390947433108547414276799048464509410306846107840606843314768484227945885303079210797145050718644396736224703195230406255617540269796885646016511 rfl
  have hInt17 : (19516277398031215234293970632265805088610072943789062540310347833195349117261687753616746196986862304069663301621472863746663367196717548296620842721856900492221275087 : Int) * 1099511627776 ≤ (683644482365 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25219683244904612665022262449002868292417331088528237608993872896375389298321047365069162324760901349560275201459049509247338343259648700759333886459730203114353983488 rfl
  have hBridge18 : (rup q11EdgeS005G001082P04AtanPositive.hi) = N3.frac (683644482365) 1099511627776 := root129_rup_cert (683644482365 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082P04AtanValue.lo = N3.frac (683644482363) (1099511627776) := by simp only [q11EdgeS005G001082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082P04AtanValue.hi = N3.frac (683644482365) (1099511627776) := by simp only [q11EdgeS005G001082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (683644482363 : Int) * 1099511627776 = (683644482363 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082P04AtanPositive.lo) = q11EdgeS005G001082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (683644482365 : Int) * 1099511627776 = (683644482365 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082P04AtanPositive.hi) = q11EdgeS005G001082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082P04 : EV := ⟨⟨((135781271227 : Rat) / 1099511627776), ((135781271231 : Rat) / 1099511627776)⟩, ⟨((639532114023 : Rat) / 2199023255552), ((639532114025 : Rat) / 2199023255552)⟩, ⟨((683644482363 : Rat) / 1099511627776), ((683644482365 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082P04AtU_exact : edge q11EdgeS005G001082P04U q11EdgeS005G001082Y = q11EdgeS005G001082P04 := by
  refine q11Edge082_exact q11EdgeS005G001082P04U q11EdgeS005G001082Y q11EdgeS005G001082P04LogArgument q11EdgeS005G001082P04AtanArgument q11EdgeS005G001082P04LogValue q11EdgeS005G001082P04AtanValue q11EdgeS005G001082P04
    q11EdgeS005G001082P04LogArgument_exact q11EdgeS005G001082P04AtanArgument_exact q11EdgeS005G001082P04LogValue_exact q11EdgeS005G001082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P04U = N3.frac (5930503140621751601491) (7612193800686790045000) := by simp only [q11EdgeS005G001082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (5930503140621751601491 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082P04LogValue.lo = N3.frac (639532114023) (1099511627776) := by simp only [q11EdgeS005G001082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082P04LogValue.hi = N3.frac (639532114025) (1099511627776) := by simp only [q11EdgeS005G001082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (639532114023 : Int) * (2199023255552 : Int) = (639532114023 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.lo) = N3.frac (639532114023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (639532114025 : Int) * (2199023255552 : Int) = (639532114025 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.hi) = N3.frac (639532114025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082P04AtanValue.lo = N3.frac (683644482363) (1099511627776) := by simp only [q11EdgeS005G001082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082P04AtanValue.hi = N3.frac (683644482365) (1099511627776) := by simp only [q11EdgeS005G001082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((639532114023 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1559491141529 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1559491141529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5930503140621751601491 : Int) * (-1559491141529 : Int) * (16739391193479017258236604579840000 : Int) = (-9248567112609535015816683488419739 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9248567112609535015816683488419739) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (683644482363 : Int) * (13077649369905482232997347328 : Int) = (8840432667798946026416484375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082P04AtanValue.lo) = N3.frac (8840432667798946026416484375) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-9248567112609535015816683488419739 : Int) * 13077649369905482232997347328 + (8840432667798946026416484375 : Int) * 16739391193479017258236604579840000) * (16739391193479017258236604579840000 : Int) = (2067186702173115897996416511580261 : Int) * 16739391193479017258236604579840000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P04AtanValue.lo)) = N3.frac (2067186702173115897996416511580261) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((639532114025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1559491141527 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1559491141527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (5930503140621751601491 : Int) * (-1559491141527 : Int) * (16739391193479017258236604579840000 : Int) = (-9248567112597674009535439985216757 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9248567112597674009535439985216757) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (683644482365 : Int) * (13077649369905482232997347328 : Int) = (8840432667824808687187890625 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082P04AtanValue.hi) = N3.frac (8840432667824808687187890625) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-9248567112597674009535439985216757 : Int) * 13077649369905482232997347328 + (8840432667824808687187890625 : Int) * 16739391193479017258236604579840000) * (16739391193479017258236604579840000 : Int) = (2067186702218081110065060014783243 : Int) * 16739391193479017258236604579840000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P04AtanValue.hi)) = N3.frac (2067186702218081110065060014783243) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (16739391193479017258236604579840000 : Nat) := by decide +kernel
  have hInt79 : (135781271227 : Int) * 16739391193479017258236604579840000 ≤ (2067186702173115897996416511580261 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2067186702173115897996416511580261 : Int) * 1099511627776 < ((135781271227 : Int)+1) * 16739391193479017258236604579840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P04AtanValue.lo))) = N3.frac (135781271227) 1099511627776 := root129_rdn_cert (135781271227 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (16739391193479017258236604579840000 : Nat) := by decide +kernel
  have hInt83 : ((135781271231 : Int)-1) * 16739391193479017258236604579840000 < (2067186702218081110065060014783243 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2067186702218081110065060014783243 : Int) * 1099511627776 ≤ (135781271231 : Int) * 16739391193479017258236604579840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P04AtanValue.hi))) = N3.frac (135781271231) 1099511627776 := root129_rup_cert (135781271231 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082P04.g.lo = N3.frac (135781271227) (1099511627776) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (135781271227 : Int) * 1099511627776 = (135781271227 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P04AtanValue.lo))) = q11EdgeS005G001082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082P04.g.hi = N3.frac (135781271231) (1099511627776) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (135781271231 : Int) * 1099511627776 = (135781271231 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P04AtanValue.hi))) = q11EdgeS005G001082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082P04.l.lo = N3.frac (639532114023) (2199023255552) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (639532114023 : Int) * 2199023255552 = (639532114023 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.lo) = q11EdgeS005G001082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082P04.l.hi = N3.frac (639532114025) (2199023255552) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (639532114025 : Int) * 2199023255552 = (639532114025 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P04LogValue.hi) = q11EdgeS005G001082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082P04.a.lo = N3.frac (683644482363) (1099511627776) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (683644482363 : Int) * 1099511627776 = (683644482363 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082P04AtanValue.lo = q11EdgeS005G001082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082P04.a.hi = N3.frac (683644482365) (1099511627776) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (683644482365 : Int) * 1099511627776 = (683644482365 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082P04AtanValue.hi = q11EdgeS005G001082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082P04_exact : edge (q11EdgeS005G001082X - pinnedEdge 4) q11EdgeS005G001082Y = q11EdgeS005G001082P04 := by
  rw [q11EdgeS005G001082P04U_exact]
  exact q11EdgeS005G001082P04AtU_exact

end Li2Lean.P0.Q11Data
end
