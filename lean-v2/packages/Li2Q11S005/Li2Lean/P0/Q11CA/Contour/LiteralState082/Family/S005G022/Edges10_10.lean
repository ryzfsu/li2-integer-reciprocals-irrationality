/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G022.Coordinates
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

def q11EdgeS005G022082F01U : Rat := ((3231345063637151576981 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082F01LogArgument : Rat := ((12882638106268717629434055971655375169074361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082F01AtanArgument : Rat := ((3231345063637151576981 : Rat) / 1562385095287500000000)
theorem q11EdgeS005G022082F01U_exact : q11EdgeS005G022082X + frequencyEdge 1 = q11EdgeS005G022082F01U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 2 + (3 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (3231345063637151576981 : Int) * 1802050350894318845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X + frequencyEdge 1) = N3.frac (3231345063637151576981) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082F01U = N3.frac (3231345063637151576981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3231345063637151576981 : Int) * 1802050350894318845000 = (3231345063637151576981 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X + frequencyEdge 1) = q11EdgeS005G022082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082F01LogArgument_exact : q11EdgeS005G022082F01U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082F01LogArgument := by
  have hBridge1 : q11EdgeS005G022082F01U = N3.frac (3231345063637151576981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3231345063637151576981 : Int) * (3231345063637151576981 : Int) * (3247385467158337676087497696522134025000000 : Int) = (10441590920292187174726399721655375169074361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F01U * q11EdgeS005G022082F01U) = N3.frac (10441590920292187174726399721655375169074361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01U ^ 2) = (q11EdgeS005G022082F01U * q11EdgeS005G022082F01U) := pow_two q11EdgeS005G022082F01U
  have hBridge8 : (q11EdgeS005G022082F01U ^ 2) = N3.frac (10441590920292187174726399721655375169074361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (312477019057500000 : Int) * (312477019057500000 : Int) * (129895418686333507043499907860885361 : Int) = (97641887439061218188306250000000000 : Int) * 360410070178863769 * 360410070178863769 := by decide +kernel
  have hBridge14 : (q11EdgeS005G022082Y * q11EdgeS005G022082Y) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G022082Y ^ 2) = (q11EdgeS005G022082Y * q11EdgeS005G022082Y) := pow_two q11EdgeS005G022082Y
  have hBridge16 : (q11EdgeS005G022082Y ^ 2) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := hBridge15.trans hBridge14
  have hInt17 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((10441590920292187174726399721655375169074361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (12882638106268717629434055971655375169074361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082F01U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (12882638106268717629434055971655375169074361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082F01LogArgument = N3.frac (12882638106268717629434055971655375169074361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12882638106268717629434055971655375169074361 : Int) * 3247385467158337676087497696522134025000000 = (12882638106268717629434055971655375169074361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082F01U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082F01AtanArgument_exact : q11EdgeS005G022082F01U / q11EdgeS005G022082Y = q11EdgeS005G022082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G022082F01U = N3.frac (3231345063637151576981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3231345063637151576981 : Int) * 360410070178863769 * (1562385095287500000000 : Int) = (3231345063637151576981 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F01U / q11EdgeS005G022082Y) = N3.frac (3231345063637151576981) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082F01AtanArgument = N3.frac (3231345063637151576981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3231345063637151576981 : Int) * 1562385095287500000000 = (3231345063637151576981 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082F01U / q11EdgeS005G022082Y) = q11EdgeS005G022082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082F01LogK : Int := 2
def q11EdgeS005G022082F01LogDown : Rat := ((1090462661233 : Rat) / 1099511627776)
def q11EdgeS005G022082F01LogUp : Rat := ((545231330617 : Rat) / 549755813888)
def q11EdgeS005G022082F01LogY : Rat := ((-9048966543 : Rat) / 2189974289009)
theorem q11EdgeS005G022082F01LogK_exact : logRed q11EdgeS005G022082F01LogArgument = q11EdgeS005G022082F01LogK := by
  have hBridge1 : q11EdgeS005G022082F01LogArgument = N3.frac (12882638106268717629434055971655375169074361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-94761305462821897374275004791859376960759 : Int) * 12882638106268717629434055971655375169074361 + (375925684554896166718934969712663674854058 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082F01LogArgument.num = (12882638106268717629434055971655375169074361 : Int) ∧ q11EdgeS005G022082F01LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (-94761305462821897374275004791859376960759) (375925684554896166718934969712663674854058) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 12882638106268717629434055971655375169074361 := by decide +kernel
  have hInt6 : (12882638106268717629434055971655375169074361 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 12882638106268717629434055971655375169074361 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3247385467158337676087497696522134025000000 := by decide +kernel
  have hInt9 : (3247385467158337676087497696522134025000000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3247385467158337676087497696522134025000000 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12989541868633350704349990786088536100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12882638106268717629434055971655375169074361 : Int) * 1 * (12989541868633350704349990786088536100000000 : Int) = (12882638106268717629434055971655375169074361 : Int) * 3247385467158337676087497696522134025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F01LogArgument / pow2z (2 : Int)) = N3.frac (12882638106268717629434055971655375169074361) (12989541868633350704349990786088536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12989541868633350704349990786088536100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (12882638106268717629434055971655375169074361 : Int) * 3 ≤ (4 : Int) * 12989541868633350704349990786088536100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G022082F01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (12989541868633350704349990786088536100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 12989541868633350704349990786088536100000000 ≤ (12882638106268717629434055971655375169074361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G022082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 141 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12882638106268717629434055971655375169074361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G022082F01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G022082F01LogDown_exact : rdn (q11EdgeS005G022082F01LogArgument / pow2z q11EdgeS005G022082F01LogK) = q11EdgeS005G022082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G022082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F01LogArgument = N3.frac (12882638106268717629434055971655375169074361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12989541868633350704349990786088536100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12882638106268717629434055971655375169074361 : Int) * 1 * (12989541868633350704349990786088536100000000 : Int) = (12882638106268717629434055971655375169074361 : Int) * 3247385467158337676087497696522134025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F01LogArgument / pow2z q11EdgeS005G022082F01LogK) = N3.frac (12882638106268717629434055971655375169074361) (12989541868633350704349990786088536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12989541868633350704349990786088536100000000 : Nat) := by decide +kernel
  have hInt17 : (1090462661233 : Int) * 12989541868633350704349990786088536100000000 ≤ (12882638106268717629434055971655375169074361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12882638106268717629434055971655375169074361 : Int) * 1099511627776 < ((1090462661233 : Int)+1) * 12989541868633350704349990786088536100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082F01LogArgument / pow2z q11EdgeS005G022082F01LogK)) = N3.frac (1090462661233) 1099511627776 := root129_rdn_cert (1090462661233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082F01LogDown = N3.frac (1090462661233) (1099511627776) := by simp only [q11EdgeS005G022082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1090462661233 : Int) * 1099511627776 = (1090462661233 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082F01LogArgument / pow2z q11EdgeS005G022082F01LogK)) = q11EdgeS005G022082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082F01LogUp_exact : rup (q11EdgeS005G022082F01LogArgument / pow2z q11EdgeS005G022082F01LogK) = q11EdgeS005G022082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G022082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F01LogArgument = N3.frac (12882638106268717629434055971655375169074361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12989541868633350704349990786088536100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12882638106268717629434055971655375169074361 : Int) * 1 * (12989541868633350704349990786088536100000000 : Int) = (12882638106268717629434055971655375169074361 : Int) * 3247385467158337676087497696522134025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F01LogArgument / pow2z q11EdgeS005G022082F01LogK) = N3.frac (12882638106268717629434055971655375169074361) (12989541868633350704349990786088536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12989541868633350704349990786088536100000000 : Nat) := by decide +kernel
  have hInt17 : ((1090462661234 : Int)-1) * 12989541868633350704349990786088536100000000 < (12882638106268717629434055971655375169074361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12882638106268717629434055971655375169074361 : Int) * 1099511627776 ≤ (1090462661234 : Int) * 12989541868633350704349990786088536100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082F01LogArgument / pow2z q11EdgeS005G022082F01LogK)) = N3.frac (1090462661234) 1099511627776 := root129_rup_cert (1090462661234 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082F01LogUp = N3.frac (545231330617) (549755813888) := by simp only [q11EdgeS005G022082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1090462661234 : Int) * 549755813888 = (545231330617 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082F01LogArgument / pow2z q11EdgeS005G022082F01LogK)) = q11EdgeS005G022082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082F01LogY_exact : logCoordinate q11EdgeS005G022082F01LogDown = q11EdgeS005G022082F01LogY := by
  have hBridge1 : q11EdgeS005G022082F01LogDown = N3.frac (1090462661233) (1099511627776) := by simp only [q11EdgeS005G022082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1090462661233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-9048966543 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082F01LogDown - (1 : Rat)) = N3.frac (-9048966543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1090462661233 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2189974289009 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082F01LogDown + (1 : Rat)) = N3.frac (2189974289009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-9048966543 : Int) * 1099511627776 * (2189974289009 : Int) = (-9048966543 : Int) * 1099511627776 * (2189974289009 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082F01LogDown - (1 : Rat)) / (q11EdgeS005G022082F01LogDown + (1 : Rat))) = N3.frac (-9048966543) (2189974289009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082F01LogDown = ((q11EdgeS005G022082F01LogDown - (1 : Rat)) / (q11EdgeS005G022082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082F01LogDown = N3.frac (-9048966543) (2189974289009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-9048966543 : Int) * 2189974289009 = (-9048966543 : Int) * 2189974289009 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082F01LogDown = q11EdgeS005G022082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082F01LogH0 : Rat := ((976907316647582556539834853843470406692130085182336235581491415951427080654117088961312548490506389678907904766774372592562572 : Rat) / 976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385)
def q11EdgeS005G022082F01LogH1 : Rat := ((203693564165752997251175931286024965774118066842120962053682001742289610812047608379539544953726701089 : Rat) / 611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755)
def q11EdgeS005G022082F01LogH2 : Rat := ((8494349347032855037801994549261160703637810278671215849971233230923519656032 : Rat) / 42471228779614926499011786406592547067833237075226820493405759374935561514785)
def q11EdgeS005G022082F01LogH3 : Rat := ((253019805058686241778595922194716146599989973494135 : Rat) / 1771115115898089240048037492540546353541281920253197)
def q11EdgeS005G022082F01LogH4 : Rat := ((52756598205884692640560532 : Rat) / 474802751265527030762006019)
def q11EdgeS005G022082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082F01LogP1 : Rat := ((81883795496333370849 : Rat) / 4795987386520475058202081)
def q11EdgeS005G022082F01LogP2 : Rat := ((6704955964885345226863798928330962980801 : Rat) / 23001495011663496624000486916110991604432232730561)
def q11EdgeS005G022082F01LogP3 : Rat := ((549027243040592202506396478619054215580758641554193200070049 : Rat) / 110314879947051757140290354302837784591774641753835897385469504869962497441)
def q11EdgeS005G022082F01LogP4 : Rat := ((44956434491051570814902559451149509199559381928983510132208713257316683094601601 : Rat) / 529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721)
def q11EdgeS005G022082F01LogP5 : Rat := ((3681203488109574831331337992330256101513993769088834160401602689631197825211187135983300379042129249 : Rat) / 2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401)
def q11EdgeS005G022082F01LogP6 : Rat := ((301430913600753499060416823946575867056487174735237492935565550468877846850715836370120118168445627090699358938506862401 : Rat) / 12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481)
theorem q11EdgeS005G022082F01LogH6_exact : hsum (q11EdgeS005G022082F01LogY ^ 2) 6 0 = q11EdgeS005G022082F01LogH6 := by
  have hBridge1 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge8 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082F01LogH5_exact : hsum (q11EdgeS005G022082F01LogY ^ 2) 5 1 = q11EdgeS005G022082F01LogH5 := by
  have hBridge1 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge8 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (81883795496333370849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4795987386520475058202081 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH6)) = q11EdgeS005G022082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 5 0 q11EdgeS005G022082F01LogH6 q11EdgeS005G022082F01LogH5 q11EdgeS005G022082F01LogH6_exact hBridge32
theorem q11EdgeS005G022082F01LogH4_exact : hsum (q11EdgeS005G022082F01LogY ^ 2) 4 2 = q11EdgeS005G022082F01LogH4 := by
  have hBridge1 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge8 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F01LogH4 = N3.frac (52756598205884692640560532) (474802751265527030762006019) := by simp only [q11EdgeS005G022082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52755861251725225640222891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (81883795496333370849 : Int) * (1 : Int) * (52755861251725225640222891 : Int) = (81883795496333370849 : Int) * 4795987386520475058202081 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH5) = N3.frac (81883795496333370849) (52755861251725225640222891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52755861251725225640222891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (474802751265527030762006019 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52755861251725225640222891 + (81883795496333370849 : Int) * 9) * (474802751265527030762006019 : Int) = (52756598205884692640560532 : Int) * 9 * 52755861251725225640222891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH5)) = N3.frac (52756598205884692640560532) (474802751265527030762006019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (474802751265527030762006019 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (474802751265527030762006019 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52756598205884692640560532 : Int) * 474802751265527030762006019 = (52756598205884692640560532 : Int) * 474802751265527030762006019 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH5)) = q11EdgeS005G022082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 4 1 q11EdgeS005G022082F01LogH5 q11EdgeS005G022082F01LogH4 q11EdgeS005G022082F01LogH5_exact hBridge32
theorem q11EdgeS005G022082F01LogH3_exact : hsum (q11EdgeS005G022082F01LogY ^ 2) 3 3 = q11EdgeS005G022082F01LogH3 := by
  have hBridge1 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge8 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F01LogH3 = N3.frac (253019805058686241778595922194716146599989973494135) (1771115115898089240048037492540546353541281920253197) := by simp only [q11EdgeS005G022082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F01LogH4 = N3.frac (52756598205884692640560532) (474802751265527030762006019) := by simp only [q11EdgeS005G022082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (474802751265527030762006019 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (253016445128298462864005356077220907648754560036171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (81883795496333370849 : Int) * (52756598205884692640560532 : Int) * (253016445128298462864005356077220907648754560036171 : Int) = (479990055396987798652302499319850176487636852 : Int) * 4795987386520475058202081 * 474802751265527030762006019 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH4) = N3.frac (479990055396987798652302499319850176487636852) (253016445128298462864005356077220907648754560036171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (253016445128298462864005356077220907648754560036171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1771115115898089240048037492540546353541281920253197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 253016445128298462864005356077220907648754560036171 + (479990055396987798652302499319850176487636852 : Int) * 7) * (1771115115898089240048037492540546353541281920253197 : Int) = (253019805058686241778595922194716146599989973494135 : Int) * 7 * 253016445128298462864005356077220907648754560036171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH4)) = N3.frac (253019805058686241778595922194716146599989973494135) (1771115115898089240048037492540546353541281920253197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1771115115898089240048037492540546353541281920253197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1771115115898089240048037492540546353541281920253197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (253019805058686241778595922194716146599989973494135 : Int) * 1771115115898089240048037492540546353541281920253197 = (253019805058686241778595922194716146599989973494135 : Int) * 1771115115898089240048037492540546353541281920253197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH4)) = q11EdgeS005G022082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 3 2 q11EdgeS005G022082F01LogH4 q11EdgeS005G022082F01LogH3 q11EdgeS005G022082F01LogH4_exact hBridge32
theorem q11EdgeS005G022082F01LogH2_exact : hsum (q11EdgeS005G022082F01LogY ^ 2) 2 4 = q11EdgeS005G022082F01LogH2 := by
  have hBridge1 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge8 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F01LogH2 = N3.frac (8494349347032855037801994549261160703637810278671215849971233230923519656032) (42471228779614926499011786406592547067833237075226820493405759374935561514785) := by simp only [q11EdgeS005G022082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F01LogH3 = N3.frac (253019805058686241778595922194716146599989973494135) (1771115115898089240048037492540546353541281920253197) := by simp only [q11EdgeS005G022082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1771115115898089240048037492540546353541281920253197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8494245755922985299802357281318509413566647415045364098681151874987112302957 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (81883795496333370849 : Int) * (253019805058686241778595922194716146599989973494135 : Int) * (8494245755922985299802357281318509413566647415045364098681151874987112302957 : Int) = (20718221973947599927453588530258014232572725170350258016271187281470615 : Int) * 4795987386520475058202081 * 1771115115898089240048037492540546353541281920253197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH3) = N3.frac (20718221973947599927453588530258014232572725170350258016271187281470615) (8494245755922985299802357281318509413566647415045364098681151874987112302957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8494245755922985299802357281318509413566647415045364098681151874987112302957 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (42471228779614926499011786406592547067833237075226820493405759374935561514785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8494245755922985299802357281318509413566647415045364098681151874987112302957 + (20718221973947599927453588530258014232572725170350258016271187281470615 : Int) * 5) * (42471228779614926499011786406592547067833237075226820493405759374935561514785 : Int) = (8494349347032855037801994549261160703637810278671215849971233230923519656032 : Int) * 5 * 8494245755922985299802357281318509413566647415045364098681151874987112302957 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH3)) = N3.frac (8494349347032855037801994549261160703637810278671215849971233230923519656032) (42471228779614926499011786406592547067833237075226820493405759374935561514785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42471228779614926499011786406592547067833237075226820493405759374935561514785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42471228779614926499011786406592547067833237075226820493405759374935561514785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8494349347032855037801994549261160703637810278671215849971233230923519656032 : Int) * 42471228779614926499011786406592547067833237075226820493405759374935561514785 = (8494349347032855037801994549261160703637810278671215849971233230923519656032 : Int) * 42471228779614926499011786406592547067833237075226820493405759374935561514785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH3)) = q11EdgeS005G022082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 2 3 q11EdgeS005G022082F01LogH3 q11EdgeS005G022082F01LogH2 q11EdgeS005G022082F01LogH3_exact hBridge32
theorem q11EdgeS005G022082F01LogH1_exact : hsum (q11EdgeS005G022082F01LogY ^ 2) 1 5 = q11EdgeS005G022082F01LogH1 := by
  have hBridge1 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge8 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F01LogH1 = N3.frac (203693564165752997251175931286024965774118066842120962053682001742289610812047608379539544953726701089) (611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755) := by simp only [q11EdgeS005G022082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F01LogH2 = N3.frac (8494349347032855037801994549261160703637810278671215849971233230923519656032) (42471228779614926499011786406592547067833237075226820493405759374935561514785) := by simp only [q11EdgeS005G022082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42471228779614926499011786406592547067833237075226820493405759374935561514785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (203691477517058576697561645541596383413441159690664226680331556282802059928067471887926643938999267585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (81883795496333370849 : Int) * (8494349347032855037801994549261160703637810278671215849971233230923519656032 : Int) * (203691477517058576697561645541596383413441159690664226680331556282802059928067471887926643938999267585 : Int) = (695549564806851204761914809527453558969050485578457783481819829183627993378830537633671575811168 : Int) * 4795987386520475058202081 * 42471228779614926499011786406592547067833237075226820493405759374935561514785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH2) = N3.frac (695549564806851204761914809527453558969050485578457783481819829183627993378830537633671575811168) (203691477517058576697561645541596383413441159690664226680331556282802059928067471887926643938999267585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (203691477517058576697561645541596383413441159690664226680331556282802059928067471887926643938999267585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 203691477517058576697561645541596383413441159690664226680331556282802059928067471887926643938999267585 + (695549564806851204761914809527453558969050485578457783481819829183627993378830537633671575811168 : Int) * 3) * (611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755 : Int) = (203693564165752997251175931286024965774118066842120962053682001742289610812047608379539544953726701089 : Int) * 3 * 203691477517058576697561645541596383413441159690664226680331556282802059928067471887926643938999267585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH2)) = N3.frac (203693564165752997251175931286024965774118066842120962053682001742289610812047608379539544953726701089) (611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (203693564165752997251175931286024965774118066842120962053682001742289610812047608379539544953726701089 : Int) * 611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755 = (203693564165752997251175931286024965774118066842120962053682001742289610812047608379539544953726701089 : Int) * 611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH2)) = q11EdgeS005G022082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 1 4 q11EdgeS005G022082F01LogH2 q11EdgeS005G022082F01LogH1 q11EdgeS005G022082F01LogH2_exact hBridge32
theorem q11EdgeS005G022082F01LogH0_exact : hsum (q11EdgeS005G022082F01LogY ^ 2) 0 6 = q11EdgeS005G022082F01LogH0 := by
  have hBridge1 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge8 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F01LogH0 = N3.frac (976907316647582556539834853843470406692130085182336235581491415951427080654117088961312548490506389678907904766774372592562572) (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385) := by simp only [q11EdgeS005G022082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F01LogH1 = N3.frac (203693564165752997251175931286024965774118066842120962053682001742289610812047608379539544953726701089) (611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755) := by simp only [q11EdgeS005G022082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (81883795496333370849 : Int) * (203693564165752997251175931286024965774118066842120962053682001742289610812047608379539544953726701089 : Int) * (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 : Int) = (5559734050689259256728704385453378588886490306578135019289289939520696979678661141442134646756587529125564677066669718187 : Int) * 4795987386520475058202081 * 611074432551175730092684936624789150240323479071992680040994668848406179784202415663779931816997802755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH1) = N3.frac (5559734050689259256728704385453378588886490306578135019289289939520696979678661141442134646756587529125564677066669718187) (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 + (5559734050689259256728704385453378588886490306578135019289289939520696979678661141442134646756587529125564677066669718187 : Int) * 1) * (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 : Int) = (976907316647582556539834853843470406692130085182336235581491415951427080654117088961312548490506389678907904766774372592562572 : Int) * 1 * 976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH1)) = N3.frac (976907316647582556539834853843470406692130085182336235581491415951427080654117088961312548490506389678907904766774372592562572) (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (976907316647582556539834853843470406692130085182336235581491415951427080654117088961312548490506389678907904766774372592562572 : Int) * 976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 = (976907316647582556539834853843470406692130085182336235581491415951427080654117088961312548490506389678907904766774372592562572 : Int) * 976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082F01LogY ^ 2) * q11EdgeS005G022082F01LogH1)) = q11EdgeS005G022082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 0 5 q11EdgeS005G022082F01LogH1 q11EdgeS005G022082F01LogH0 q11EdgeS005G022082F01LogH1_exact hBridge32
theorem q11EdgeS005G022082F01LogP0_exact : (q11EdgeS005G022082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082F01LogP0 := by
  have hBridge1 : q11EdgeS005G022082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082F01LogP1_exact : (q11EdgeS005G022082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082F01LogP1 := by
  have hBridge1 : q11EdgeS005G022082F01LogP1 = N3.frac (81883795496333370849) (4795987386520475058202081) := by simp only [q11EdgeS005G022082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge10 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (81883795496333370849 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 1 * 4795987386520475058202081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F01LogP0 * (q11EdgeS005G022082F01LogY ^ 2)) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81883795496333370849 : Int) * 4795987386520475058202081 = (81883795496333370849 : Int) * 4795987386520475058202081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F01LogP0 * (q11EdgeS005G022082F01LogY ^ 2)) = q11EdgeS005G022082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 0 q11EdgeS005G022082F01LogP0 q11EdgeS005G022082F01LogP1 q11EdgeS005G022082F01LogP0_exact hBridge19
theorem q11EdgeS005G022082F01LogP2_exact : (q11EdgeS005G022082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082F01LogP2 := by
  have hBridge1 : q11EdgeS005G022082F01LogP2 = N3.frac (6704955964885345226863798928330962980801) (23001495011663496624000486916110991604432232730561) := by simp only [q11EdgeS005G022082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F01LogP1 = N3.frac (81883795496333370849) (4795987386520475058202081) := by simp only [q11EdgeS005G022082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge10 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge9.trans hBridge8
  have hInt11 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23001495011663496624000486916110991604432232730561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81883795496333370849 : Int) * (81883795496333370849 : Int) * (23001495011663496624000486916110991604432232730561 : Int) = (6704955964885345226863798928330962980801 : Int) * 4795987386520475058202081 * 4795987386520475058202081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F01LogP1 * (q11EdgeS005G022082F01LogY ^ 2)) = N3.frac (6704955964885345226863798928330962980801) (23001495011663496624000486916110991604432232730561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23001495011663496624000486916110991604432232730561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23001495011663496624000486916110991604432232730561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6704955964885345226863798928330962980801 : Int) * 23001495011663496624000486916110991604432232730561 = (6704955964885345226863798928330962980801 : Int) * 23001495011663496624000486916110991604432232730561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F01LogP1 * (q11EdgeS005G022082F01LogY ^ 2)) = q11EdgeS005G022082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 1 q11EdgeS005G022082F01LogP1 q11EdgeS005G022082F01LogP2 q11EdgeS005G022082F01LogP1_exact hBridge19
theorem q11EdgeS005G022082F01LogP3_exact : (q11EdgeS005G022082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082F01LogP3 := by
  have hBridge1 : q11EdgeS005G022082F01LogP3 = N3.frac (549027243040592202506396478619054215580758641554193200070049) (110314879947051757140290354302837784591774641753835897385469504869962497441) := by simp only [q11EdgeS005G022082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F01LogP2 = N3.frac (6704955964885345226863798928330962980801) (23001495011663496624000486916110991604432232730561) := by simp only [q11EdgeS005G022082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge10 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge9.trans hBridge8
  have hInt11 : (23001495011663496624000486916110991604432232730561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (110314879947051757140290354302837784591774641753835897385469504869962497441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6704955964885345226863798928330962980801 : Int) * (81883795496333370849 : Int) * (110314879947051757140290354302837784591774641753835897385469504869962497441 : Int) = (549027243040592202506396478619054215580758641554193200070049 : Int) * 23001495011663496624000486916110991604432232730561 * 4795987386520475058202081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F01LogP2 * (q11EdgeS005G022082F01LogY ^ 2)) = N3.frac (549027243040592202506396478619054215580758641554193200070049) (110314879947051757140290354302837784591774641753835897385469504869962497441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (110314879947051757140290354302837784591774641753835897385469504869962497441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (110314879947051757140290354302837784591774641753835897385469504869962497441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549027243040592202506396478619054215580758641554193200070049 : Int) * 110314879947051757140290354302837784591774641753835897385469504869962497441 = (549027243040592202506396478619054215580758641554193200070049 : Int) * 110314879947051757140290354302837784591774641753835897385469504869962497441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F01LogP2 * (q11EdgeS005G022082F01LogY ^ 2)) = q11EdgeS005G022082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 2 q11EdgeS005G022082F01LogP2 q11EdgeS005G022082F01LogP3 q11EdgeS005G022082F01LogP2_exact hBridge19
theorem q11EdgeS005G022082F01LogP4_exact : (q11EdgeS005G022082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082F01LogP4 := by
  have hBridge1 : q11EdgeS005G022082F01LogP4 = N3.frac (44956434491051570814902559451149509199559381928983510132208713257316683094601601) (529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721) := by simp only [q11EdgeS005G022082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F01LogP3 = N3.frac (549027243040592202506396478619054215580758641554193200070049) (110314879947051757140290354302837784591774641753835897385469504869962497441) := by simp only [q11EdgeS005G022082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge10 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge9.trans hBridge8
  have hInt11 : (110314879947051757140290354302837784591774641753835897385469504869962497441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549027243040592202506396478619054215580758641554193200070049 : Int) * (81883795496333370849 : Int) * (529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721 : Int) = (44956434491051570814902559451149509199559381928983510132208713257316683094601601 : Int) * 110314879947051757140290354302837784591774641753835897385469504869962497441 * 4795987386520475058202081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F01LogP3 * (q11EdgeS005G022082F01LogY ^ 2)) = N3.frac (44956434491051570814902559451149509199559381928983510132208713257316683094601601) (529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44956434491051570814902559451149509199559381928983510132208713257316683094601601 : Int) * 529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721 = (44956434491051570814902559451149509199559381928983510132208713257316683094601601 : Int) * 529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F01LogP3 * (q11EdgeS005G022082F01LogY ^ 2)) = q11EdgeS005G022082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 3 q11EdgeS005G022082F01LogP3 q11EdgeS005G022082F01LogP4 q11EdgeS005G022082F01LogP3_exact hBridge19
theorem q11EdgeS005G022082F01LogP5_exact : (q11EdgeS005G022082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082F01LogP5 := by
  have hBridge1 : q11EdgeS005G022082F01LogP5 = N3.frac (3681203488109574831331337992330256101513993769088834160401602689631197825211187135983300379042129249) (2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401) := by simp only [q11EdgeS005G022082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F01LogP4 = N3.frac (44956434491051570814902559451149509199559381928983510132208713257316683094601601) (529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721) := by simp only [q11EdgeS005G022082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge10 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge9.trans hBridge8
  have hInt11 : (529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44956434491051570814902559451149509199559381928983510132208713257316683094601601 : Int) * (81883795496333370849 : Int) * (2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401 : Int) = (3681203488109574831331337992330256101513993769088834160401602689631197825211187135983300379042129249 : Int) * 529068772771580718694965313095055541333613401793933056312549496838446908904071355553056218023374721 * 4795987386520475058202081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F01LogP4 * (q11EdgeS005G022082F01LogY ^ 2)) = N3.frac (3681203488109574831331337992330256101513993769088834160401602689631197825211187135983300379042129249) (2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3681203488109574831331337992330256101513993769088834160401602689631197825211187135983300379042129249 : Int) * 2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401 = (3681203488109574831331337992330256101513993769088834160401602689631197825211187135983300379042129249 : Int) * 2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F01LogP4 * (q11EdgeS005G022082F01LogY ^ 2)) = q11EdgeS005G022082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 4 q11EdgeS005G022082F01LogP4 q11EdgeS005G022082F01LogP5 q11EdgeS005G022082F01LogP4_exact hBridge19
theorem q11EdgeS005G022082F01LogP6_exact : (q11EdgeS005G022082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082F01LogP6 := by
  have hBridge1 : q11EdgeS005G022082F01LogP6 = N3.frac (301430913600753499060416823946575867056487174735237492935565550468877846850715836370120118168445627090699358938506862401) (12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481) := by simp only [q11EdgeS005G022082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F01LogP5 = N3.frac (3681203488109574831331337992330256101513993769088834160401602689631197825211187135983300379042129249) (2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401) := by simp only [q11EdgeS005G022082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge10 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge9.trans hBridge8
  have hInt11 : (2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3681203488109574831331337992330256101513993769088834160401602689631197825211187135983300379042129249 : Int) * (81883795496333370849 : Int) * (12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481 : Int) = (301430913600753499060416823946575867056487174735237492935565550468877846850715836370120118168445627090699358938506862401 : Int) * 2537407160814368486443060065296324554061145970628648460899927601718149506382175091688756120404830215821763062862590404994401 * 4795987386520475058202081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F01LogP5 * (q11EdgeS005G022082F01LogY ^ 2)) = N3.frac (301430913600753499060416823946575867056487174735237492935565550468877846850715836370120118168445627090699358938506862401) (12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (301430913600753499060416823946575867056487174735237492935565550468877846850715836370120118168445627090699358938506862401 : Int) * 12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481 = (301430913600753499060416823946575867056487174735237492935565550468877846850715836370120118168445627090699358938506862401 : Int) * 12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F01LogP5 * (q11EdgeS005G022082F01LogY ^ 2)) = q11EdgeS005G022082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01LogY ^ 2) 5 q11EdgeS005G022082F01LogP5 q11EdgeS005G022082F01LogP6 q11EdgeS005G022082F01LogP5_exact hBridge19
def q11EdgeS005G022082F01LogPositive : QI := ⟨((189395045127 : Rat) / 137438953472), ((757580180509 : Rat) / 549755813888)⟩
theorem q11EdgeS005G022082F01LogPositive_exact : logPos q11EdgeS005G022082F01LogArgument q11EdgeS005G022082F01LogK = q11EdgeS005G022082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082F01LogArgument q11EdgeS005G022082F01LogK q11EdgeS005G022082F01LogDown q11EdgeS005G022082F01LogUp q11EdgeS005G022082F01LogY q11EdgeS005G022082F01LogH0 q11EdgeS005G022082F01LogP6 q11EdgeS005G022082F01LogPositive
    q11EdgeS005G022082F01LogDown_exact q11EdgeS005G022082F01LogUp_exact q11EdgeS005G022082F01LogY_exact q11EdgeS005G022082F01LogH0_exact q11EdgeS005G022082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F01LogDown = N3.frac (1090462661233) (1099511627776) := by simp only [q11EdgeS005G022082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082F01LogUp = N3.frac (545231330617) (549755813888) := by simp only [q11EdgeS005G022082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082F01LogY = N3.frac (-9048966543) (2189974289009) := by simp only [q11EdgeS005G022082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082F01LogH0 = N3.frac (976907316647582556539834853843470406692130085182336235581491415951427080654117088961312548490506389678907904766774372592562572) (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385) := by simp only [q11EdgeS005G022082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082F01LogP6 = N3.frac (301430913600753499060416823946575867056487174735237492935565550468877846850715836370120118168445627090699358938506862401) (12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481) := by simp only [q11EdgeS005G022082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1090462661233 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2189974289009 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-9048966543 : Int) * 1 < (0 : Int) * 2189974289009 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082F01LogY) = N3.frac (9048966543) (2189974289009) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9048966543) (2189974289009))
  have hInt18 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-9048966543 : Int) * (976907316647582556539834853843470406692130085182336235581491415951427080654117088961312548490506389678907904766774372592562572 : Int) * (2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465 : Int) = (-8840001623955881475959371439174858669167688442218700650353481972986160165943268093215471872656657473332158143012771515619914884662028596 : Int) * 2189974289009 * 976901756913531867280578125139084953313541198692029657446472126661487559957137410300171106355859633091378779202097305922844385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0) = N3.frac (-8840001623955881475959371439174858669167688442218700650353481972986160165943268093215471872656657473332158143012771515619914884662028596) (2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-8840001623955881475959371439174858669167688442218700650353481972986160165943268093215471872656657473332158143012771515619914884662028596 : Int) * (2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465 : Int) = (-17680003247911762951918742878349717338335376884437401300706963945972320331886536186430943745313314946664316286025543031239829769324057192 : Int) * 1 * 2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0)) = N3.frac (-17680003247911762951918742878349717338335376884437401300706963945972320331886536186430943745313314946664316286025543031239829769324057192) (2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26650613409001112251080702666231495307456581886416076987554232248233464085433077230920627156638220200225598696247050028203841183560842867134284425267384388945329 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9048966543 : Int) * (301430913600753499060416823946575867056487174735237492935565550468877846850715836370120118168445627090699358938506862401 : Int) * (26650613409001112251080702666231495307456581886416076987554232248233464085433077230920627156638220200225598696247050028203841183560842867134284425267384388945329 : Int) = (2727638252199142072587893775526886240405368335287758956733131520976253598906005518913479514197470917858392925506096592242553649743 : Int) * 2189974289009 * 12169372737732441888244063622080861212730819478356670155523009529192585420198211268652407112903939912971947789397221776286920685201825481781931548481 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) = N3.frac (2727638252199142072587893775526886240405368335287758956733131520976253598906005518913479514197470917858392925506096592242553649743) (26650613409001112251080702666231495307456581886416076987554232248233464085433077230920627156638220200225598696247050028203841183560842867134284425267384388945329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2189974289009 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-9048966543 : Int) * (-9048966543 : Int) * (4795987386520475058202081 : Int) = (81883795496333370849 : Int) * 2189974289009 * 2189974289009 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) = N3.frac (81883795496333370849) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082F01LogY ^ 2) = (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogY) := pow_two q11EdgeS005G022082F01LogY
  have hBridge39 : (q11EdgeS005G022082F01LogY ^ 2) = N3.frac (81883795496333370849) (4795987386520475058202081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4795987386520475058202081 - (81883795496333370849 : Int) * 1) * (4795987386520475058202081 : Int) = (4795905502724978724831232 : Int) * 1 * 4795987386520475058202081 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2)) = N3.frac (4795905502724978724831232) (4795987386520475058202081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26650613409001112251080702666231495307456581886416076987554232248233464085433077230920627156638220200225598696247050028203841183560842867134284425267384388945329 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4795987386520475058202081 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (26650158392504536823623712152922532576188485684806150906634123782339422510052177209128925988075845921364140236025865715620618380122998745805829898530735194636288 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4795905502724978724831232 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2727638252199142072587893775526886240405368335287758956733131520976253598906005518913479514197470917858392925506096592242553649743 : Int) * 4795987386520475058202081 * (26650158392504536823623712152922532576188485684806150906634123782339422510052177209128925988075845921364140236025865715620618380122998745805829898530735194636288 : Int) = (2727638252199142072587893775526886240405368335287758956733131520976253598906005518913479514197470917858392925506096592242553649743 : Int) * 26650613409001112251080702666231495307456581886416076987554232248233464085433077230920627156638220200225598696247050028203841183560842867134284425267384388945329 * (4795905502724978724831232 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2))) = N3.frac (2727638252199142072587893775526886240405368335287758956733131520976253598906005518913479514197470917858392925506096592242553649743) (26650158392504536823623712152922532576188485684806150906634123782339422510052177209128925988075845921364140236025865715620618380122998745805829898530735194636288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (26650158392504536823623712152922532576188485684806150906634123782339422510052177209128925988075845921364140236025865715620618380122998745805829898530735194636288 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (13325079196252268411811856076461266288094242842403075453317061891169711255026088604564462994037922960682070118012932857810309190061499372902914949265367597318144 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2727638252199142072587893775526886240405368335287758956733131520976253598906005518913479514197470917858392925506096592242553649743 : Int) * (13325079196252268411811856076461266288094242842403075453317061891169711255026088604564462994037922960682070118012932857810309190061499372902914949265367597318144 : Int) = (2727638252199142072587893775526886240405368335287758956733131520976253598906005518913479514197470917858392925506096592242553649743 : Int) * 1 * 26650158392504536823623712152922532576188485684806150906634123782339422510052177209128925988075845921364140236025865715620618380122998745805829898530735194636288 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2)))) = N3.frac (2727638252199142072587893775526886240405368335287758956733131520976253598906005518913479514197470917858392925506096592242553649743) (13325079196252268411811856076461266288094242842403075453317061891169711255026088604564462994037922960682070118012932857810309190061499372902914949265367597318144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G022082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G022082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G022082F01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((545231330617 : Int) * 1099511627776 - (1090462661233 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082F01LogUp - q11EdgeS005G022082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1090462661233 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1090462661233 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1090462661233 : Int) = (1 : Int) * 1099511627776 * (1090462661233 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082F01LogUp - q11EdgeS005G022082F01LogDown) / q11EdgeS005G022082F01LogDown) = N3.frac (1) (1090462661233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (13325079196252268411811856076461266288094242842403075453317061891169711255026088604564462994037922960682070118012932857810309190061499372902914949265367597318144 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-17680003247911762951918742878349717338335376884437401300706963945972320331886536186430943745313314946664316286025543031239829769324057192 : Int) * 13325079196252268411811856076461266288094242842403075453317061891169711255026088604564462994037922960682070118012932857810309190061499372902914949265367597318144 - (2727638252199142072587893775526886240405368335287758956733131520976253598906005518913479514197470917858392925506096592242553649743 : Int) * 2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465) * (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 : Int) = (-3854164766584341825514089566297350982860916122689685424550722815208343655228497641871799700622071367983465888833117647686990920557114880445476375654578364823757 : Int) * 2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465 * 13325079196252268411811856076461266288094242842403075453317061891169711255026088604564462994037922960682070118012932857810309190061499372902914949265367597318144 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2))))) = N3.frac (-3854164766584341825514089566297350982860916122689685424550722815208343655228497641871799700622071367983465888833117647686990920557114880445476375654578364823757) (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3854164766584341825514089566297350982860916122689685424550722815208343655228497641871799700622071367983465888833117647686990920557114880445476375654578364823757 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040) * (44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000 : Int) = (61290999462779292964994812842947079799392013478829477096197722393519944912834979320411379488268601020825314380946276546324814031599476091290849906740178826429530761618917475011 : Int) * 466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2))))) + ((q11EdgeS005G022082F01LogK : Rat) * L2.lo)) = N3.frac (61290999462779292964994812842947079799392013478829477096197722393519944912834979320411379488268601020825314380946276546324814031599476091290849906740178826429530761618917475011) (44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (13325079196252268411811856076461266288094242842403075453317061891169711255026088604564462994037922960682070118012932857810309190061499372902914949265367597318144 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-17680003247911762951918742878349717338335376884437401300706963945972320331886536186430943745313314946664316286025543031239829769324057192 : Int) * 13325079196252268411811856076461266288094242842403075453317061891169711255026088604564462994037922960682070118012932857810309190061499372902914949265367597318144 + (2727638252199142072587893775526886240405368335287758956733131520976253598906005518913479514197470917858392925506096592242553649743 : Int) * 2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465) * (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 : Int) = (-3854164766584341825514089566106416305206976177608532860263840778379967871758354514900480494153733616060045502509174081693167956307027375660049614197599609341747 : Int) * 2139389730528354901338848229915945799869672345257607249821479618060827411939430258637032731912718620920295850710623443860015496651322864465 * 13325079196252268411811856076461266288094242842403075453317061891169711255026088604564462994037922960682070118012932857810309190061499372902914949265367597318144 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2))))) = N3.frac (-3854164766584341825514089566106416305206976177608532860263840778379967871758354514900480494153733616060045502509174081693167956307027375660049614197599609341747) (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1090462661233 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-3854164766584341825514089566106416305206976177608532860263840778379967871758354514900480494153733616060045502509174081693167956307027375660049614197599609341747 : Int) * 1090462661233 + (1 : Int) * 466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040) * (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 : Int) = (-3854164766156653846412182384634688141748812929231570356811120192689401737165105948303585174009727699292782689264530376607652271017152359041198508777301577090867 : Int) * 466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 * 1090462661233 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2))))) + ((q11EdgeS005G022082F01LogUp - q11EdgeS005G022082F01LogDown) / q11EdgeS005G022082F01LogDown)) = N3.frac (-3854164766156653846412182384634688141748812929231570356811120192689401737165105948303585174009727699292782689264530376607652271017152359041198508777301577090867) (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3854164766156653846412182384634688141748812929231570356811120192689401737165105948303585174009727699292782689264530376607652271017152359041198508777301577090867 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040) * (44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000 : Int) = (61290999462820080469194285530229672728272603261430872103131525915771756626987848165964786615121034213174766934614417136832996896532572769209379370525501182065754940548110564669 : Int) * 466377771868829394413414962676144320083298499484107640866097166190939893925913101159756204791327303623872454130452650023360821652152478051602023224287865906135040 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2))))) + ((q11EdgeS005G022082F01LogUp - q11EdgeS005G022082F01LogDown) / q11EdgeS005G022082F01LogDown)) + ((q11EdgeS005G022082F01LogK : Rat) * L2.hi)) = N3.frac (61290999462820080469194285530229672728272603261430872103131525915771756626987848165964786615121034213174766934614417136832996896532572769209379370525501182065754940548110564669) (44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1515160361016 : Int) * 44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000 ≤ (61290999462779292964994812842947079799392013478829477096197722393519944912834979320411379488268601020825314380946276546324814031599476091290849906740178826429530761618917475011 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (61290999462779292964994812842947079799392013478829477096197722393519944912834979320411379488268601020825314380946276546324814031599476091290849906740178826429530761618917475011 : Int) * 1099511627776 < ((1515160361016 : Int)+1) * 44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2))))) + ((q11EdgeS005G022082F01LogK : Rat) * L2.lo))) = N3.frac (1515160361016) 1099511627776 := root129_rdn_cert (1515160361016 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1515160361018 : Int)-1) * 44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000 < (61290999462820080469194285530229672728272603261430872103131525915771756626987848165964786615121034213174766934614417136832996896532572769209379370525501182065754940548110564669 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (61290999462820080469194285530229672728272603261430872103131525915771756626987848165964786615121034213174766934614417136832996896532572769209379370525501182065754940548110564669 : Int) * 1099511627776 ≤ (1515160361018 : Int) * 44477250277407588425961967723478729255990838955317272268876759165853490250197706333137150267727594721209760106129899027191240468230483822975351641110216704000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2))))) + ((q11EdgeS005G022082F01LogUp - q11EdgeS005G022082F01LogDown) / q11EdgeS005G022082F01LogDown)) + ((q11EdgeS005G022082F01LogK : Rat) * L2.hi))) = N3.frac (1515160361018) 1099511627776 := root129_rup_cert (1515160361018 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082F01LogPositive.lo = N3.frac (189395045127) (137438953472) := by simp only [q11EdgeS005G022082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082F01LogPositive.hi = N3.frac (757580180509) (549755813888) := by simp only [q11EdgeS005G022082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1515160361016 : Int) * 137438953472 = (189395045127 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2))))) + ((q11EdgeS005G022082F01LogK : Rat) * L2.lo))) = q11EdgeS005G022082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1515160361018 : Int) * 549755813888 = (757580180509 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082F01LogY * q11EdgeS005G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F01LogY) * q11EdgeS005G022082F01LogP6) / ((1 : Rat) - (q11EdgeS005G022082F01LogY ^ 2))))) + ((q11EdgeS005G022082F01LogUp - q11EdgeS005G022082F01LogDown) / q11EdgeS005G022082F01LogDown)) + ((q11EdgeS005G022082F01LogK : Rat) * L2.hi))) = q11EdgeS005G022082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082F01LogValue : QI := ⟨((189395045127 : Rat) / 137438953472), ((757580180509 : Rat) / 549755813888)⟩
theorem q11EdgeS005G022082F01LogValue_exact : logI q11EdgeS005G022082F01LogArgument = q11EdgeS005G022082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082F01LogArgument q11EdgeS005G022082F01LogK q11EdgeS005G022082F01LogPositive q11EdgeS005G022082F01LogValue q11EdgeS005G022082F01LogK_exact q11EdgeS005G022082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F01LogArgument = N3.frac (12882638106268717629434055971655375169074361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (12882638106268717629434055971655375169074361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F01LogPositive.lo = N3.frac (189395045127) (137438953472) := by simp only [q11EdgeS005G022082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082F01LogPositive.hi = N3.frac (757580180509) (549755813888) := by simp only [q11EdgeS005G022082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082F01LogValue.lo = N3.frac (189395045127) (137438953472) := by simp only [q11EdgeS005G022082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082F01LogValue.hi = N3.frac (757580180509) (549755813888) := by simp only [q11EdgeS005G022082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (189395045127 : Int) * 137438953472 = (189395045127 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082F01LogPositive.lo = q11EdgeS005G022082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (757580180509 : Int) * 549755813888 = (757580180509 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082F01LogPositive.hi = q11EdgeS005G022082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082F01AtanMagnitude : Rat := ((3231345063637151576981 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082F01AtanReduced : Rat := ((1562385095287500000000 : Rat) / 3231345063637151576981)
def q11EdgeS005G022082F01AtanRatio : Rat := ((-106574873062151576981 : Rat) / 8025075222561803153962)
def q11EdgeS005G022082F01AtanDown : Rat := ((-3650442797 : Rat) / 274877906944)
def q11EdgeS005G022082F01AtanUp : Rat := ((-14601771187 : Rat) / 1099511627776)
def q11EdgeS005G022082F01AtanIndex : Nat := 2
theorem q11EdgeS005G022082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082F01AtanArgument = q11EdgeS005G022082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082F01AtanArgument = N3.frac (3231345063637151576981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1562385095287500000000 ≤ (3231345063637151576981 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G022082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082F01AtanMagnitude = N3.frac (3231345063637151576981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3231345063637151576981 : Int) * 1562385095287500000000 = (3231345063637151576981 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082F01AtanArgument = q11EdgeS005G022082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082F01AtanMagnitude = q11EdgeS005G022082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G022082F01AtanMagnitude = N3.frac (3231345063637151576981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1562385095287500000000 < (3231345063637151576981 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3231345063637151576981 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3231345063637151576981 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1562385095287500000000 * (3231345063637151576981 : Int) = (1562385095287500000000 : Int) * 1 * (3231345063637151576981 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G022082F01AtanMagnitude) = N3.frac (1562385095287500000000) (3231345063637151576981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G022082F01AtanReduced = N3.frac (1562385095287500000000) (3231345063637151576981) := by simp only [q11EdgeS005G022082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3231345063637151576981 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3231345063637151576981 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1562385095287500000000 : Int) * 3231345063637151576981 = (1562385095287500000000 : Int) * 3231345063637151576981 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G022082F01AtanMagnitude) = q11EdgeS005G022082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G022082F01AtanIndex_exact : atIdx q11EdgeS005G022082F01AtanReduced = q11EdgeS005G022082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G022082F01AtanReduced = N3.frac (1562385095287500000000) (3231345063637151576981) := by simp only [q11EdgeS005G022082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (3231345063637151576981 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 3231345063637151576981 ≤ (1562385095287500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (3231345063637151576981 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 3231345063637151576981 ≤ (1562385095287500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3231345063637151576981 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1562385095287500000000 : Int) * 8 < (5 : Int) * 3231345063637151576981 := by decide +kernel
  have hBridge37 : q11EdgeS005G022082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G022082F01AtanIndex]
theorem q11EdgeS005G022082F01AtanRatio_exact : (q11EdgeS005G022082F01AtanReduced - (q11EdgeS005G022082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082F01AtanReduced * ((q11EdgeS005G022082F01AtanIndex : Rat) / 4)) = q11EdgeS005G022082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G022082F01AtanReduced = N3.frac (1562385095287500000000) (3231345063637151576981) := by simp only [q11EdgeS005G022082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G022082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G022082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G022082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3231345063637151576981 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6462690127274303153962 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1562385095287500000000 : Int) * 2 - (1 : Int) * 3231345063637151576981) * (6462690127274303153962 : Int) = (-106574873062151576981 : Int) * 3231345063637151576981 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082F01AtanReduced - ((q11EdgeS005G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-106574873062151576981) (6462690127274303153962) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3231345063637151576981 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3231345063637151576981 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1562385095287500000000 : Int) * (1 : Int) * (3231345063637151576981 : Int) = (781192547643750000000 : Int) * 3231345063637151576981 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F01AtanReduced * ((q11EdgeS005G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (781192547643750000000) (3231345063637151576981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3231345063637151576981 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3231345063637151576981 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3231345063637151576981 + (781192547643750000000 : Int) * 1) * (3231345063637151576981 : Int) = (4012537611280901576981 : Int) * 1 * 3231345063637151576981 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082F01AtanReduced * ((q11EdgeS005G022082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4012537611280901576981) (3231345063637151576981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6462690127274303153962 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3231345063637151576981 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8025075222561803153962 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4012537611280901576981 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-106574873062151576981 : Int) * 3231345063637151576981 * (8025075222561803153962 : Int) = (-106574873062151576981 : Int) * 6462690127274303153962 * (4012537611280901576981 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082F01AtanReduced - ((q11EdgeS005G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082F01AtanReduced * ((q11EdgeS005G022082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-106574873062151576981) (8025075222561803153962) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082F01AtanRatio = N3.frac (-106574873062151576981) (8025075222561803153962) := by simp only [q11EdgeS005G022082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8025075222561803153962 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8025075222561803153962 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-106574873062151576981 : Int) * 8025075222561803153962 = (-106574873062151576981 : Int) * 8025075222561803153962 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082F01AtanReduced - ((q11EdgeS005G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082F01AtanReduced * ((q11EdgeS005G022082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082F01AtanDown_exact : rdn q11EdgeS005G022082F01AtanRatio = q11EdgeS005G022082F01AtanDown := by
  have hBridge1 : q11EdgeS005G022082F01AtanRatio = N3.frac (-106574873062151576981) (8025075222561803153962) := by simp only [q11EdgeS005G022082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8025075222561803153962 : Nat) := by decide +kernel
  have hInt3 : (-14601771188 : Int) * 8025075222561803153962 ≤ (-106574873062151576981 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-106574873062151576981 : Int) * 1099511627776 < ((-14601771188 : Int)+1) * 8025075222561803153962 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082F01AtanRatio) = N3.frac (-14601771188) 1099511627776 := root129_rdn_cert (-14601771188 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-14601771188 : Int) * 274877906944 = (-3650442797 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082F01AtanRatio) = q11EdgeS005G022082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082F01AtanUp_exact : rup q11EdgeS005G022082F01AtanRatio = q11EdgeS005G022082F01AtanUp := by
  have hBridge1 : q11EdgeS005G022082F01AtanRatio = N3.frac (-106574873062151576981) (8025075222561803153962) := by simp only [q11EdgeS005G022082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8025075222561803153962 : Nat) := by decide +kernel
  have hInt3 : ((-14601771187 : Int)-1) * 8025075222561803153962 < (-106574873062151576981 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-106574873062151576981 : Int) * 1099511627776 ≤ (-14601771187 : Int) * 8025075222561803153962 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082F01AtanRatio) = N3.frac (-14601771187) 1099511627776 := root129_rup_cert (-14601771187 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082F01AtanUp = N3.frac (-14601771187) (1099511627776) := by simp only [q11EdgeS005G022082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-14601771187 : Int) * 1099511627776 = (-14601771187 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082F01AtanRatio) = q11EdgeS005G022082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082F01AtanH0 : Rat := ((8532495380443000606718498648731338941534424178265564180842702990119336475980633030373915129061438326586586200356850413 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G022082F01AtanH1 : Rat := ((37640441857993111307618179343839721623633140694440789705302596308331412364940282952874195042203 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G022082F01AtanH2 : Rat := ((298894235950410668858951511584141921826648975103482204536047545154221853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G022082F01AtanH3 : Rat := ((565112568979348522999275911217693649920045005359 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G022082F01AtanH4 : Rat := ((831016569391530034961615 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G022082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082F01AtanP1 : Rat := ((13325732614169183209 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G022082F01AtanP2 : Rat := ((177575149704332253407853579610207537681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G022082F01AtanP3 : Rat := ((2366318963880995499994781421382129846584927508514859998329 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G022082F01AtanP4 : Rat := ((31532933792516011184894637529516801257542594963742148310299659640709034857761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G022082F01AtanP5 : Rat := ((420199444259368162291941654436930793282727055858697184895138301886986332058151550269782864535049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G022082F01AtanP6 : Rat := ((5599465438822828085686788427924309962046937090834928259888429279795817333691594960981443670516013086143337882792241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G022082F01AtanH6_exact : hsum (-q11EdgeS005G022082F01AtanDown ^ 2) 6 0 = q11EdgeS005G022082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge8 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (-13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082F01AtanH5_exact : hsum (-q11EdgeS005G022082F01AtanDown ^ 2) 5 1 = q11EdgeS005G022082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge8 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (-13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-13325732614169183209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH6)) = q11EdgeS005G022082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F01AtanDown ^ 2) 5 0 q11EdgeS005G022082F01AtanH6 q11EdgeS005G022082F01AtanH5 q11EdgeS005G022082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8f371902621fc168 : q11EdgeS005G022082F01AtanH4 = N3.frac (831016569391530034961615) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanH4_exact : hsum (-q11EdgeS005G022082F01AtanDown ^ 2) 4 2 = q11EdgeS005G022082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge8 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (-13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F01AtanH4 = N3.frac (831016569391530034961615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8f371902621fc168
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13325732614169183209 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-13325732614169183209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH5) = N3.frac (-13325732614169183209) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-13325732614169183209 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831016569391530034961615 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH5)) = N3.frac (831016569391530034961615) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831016569391530034961615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831016569391530034961615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH5)) = q11EdgeS005G022082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F01AtanDown ^ 2) 4 1 q11EdgeS005G022082F01AtanH5 q11EdgeS005G022082F01AtanH4 q11EdgeS005G022082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a0542e18b44a2c3d : q11EdgeS005G022082F01AtanH3 = N3.frac (565112568979348522999275911217693649920045005359) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanH3_exact : hsum (-q11EdgeS005G022082F01AtanDown ^ 2) 3 3 = q11EdgeS005G022082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge8 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (-13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F01AtanH3 = N3.frac (565112568979348522999275911217693649920045005359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a0542e18b44a2c3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F01AtanH4 = N3.frac (831016569391530034961615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8f371902621fc168
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13325732614169183209 : Int) * (831016569391530034961615 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-11073904601655699972190383472346298217522535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH4) = N3.frac (-11073904601655699972190383472346298217522535) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-11073904601655699972190383472346298217522535 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565112568979348522999275911217693649920045005359 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH4)) = N3.frac (565112568979348522999275911217693649920045005359) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565112568979348522999275911217693649920045005359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565112568979348522999275911217693649920045005359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH4)) = q11EdgeS005G022082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F01AtanDown ^ 2) 3 2 q11EdgeS005G022082F01AtanH4 q11EdgeS005G022082F01AtanH3 q11EdgeS005G022082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f2326517ca4952c : q11EdgeS005G022082F01AtanH2 = N3.frac (298894235950410668858951511584141921826648975103482204536047545154221853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanH2_exact : hsum (-q11EdgeS005G022082F01AtanDown ^ 2) 2 4 = q11EdgeS005G022082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge8 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (-13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F01AtanH2 = N3.frac (298894235950410668858951511584141921826648975103482204536047545154221853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7f2326517ca4952c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F01AtanH3 = N3.frac (565112568979348522999275911217693649920045005359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a0542e18b44a2c3d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13325732614169183209 : Int) * (565112568979348522999275911217693649920045005359 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-7530538991125036863270340146348616527936450729532626885857057817031 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH3) = N3.frac (-7530538991125036863270340146348616527936450729532626885857057817031) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-7530538991125036863270340146348616527936450729532626885857057817031 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298894235950410668858951511584141921826648975103482204536047545154221853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH3)) = N3.frac (298894235950410668858951511584141921826648975103482204536047545154221853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298894235950410668858951511584141921826648975103482204536047545154221853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298894235950410668858951511584141921826648975103482204536047545154221853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH3)) = q11EdgeS005G022082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F01AtanDown ^ 2) 2 3 q11EdgeS005G022082F01AtanH3 q11EdgeS005G022082F01AtanH2 q11EdgeS005G022082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_49aa59d3c39c20ae : q11EdgeS005G022082F01AtanH1 = N3.frac (37640441857993111307618179343839721623633140694440789705302596308331412364940282952874195042203) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanH1_exact : hsum (-q11EdgeS005G022082F01AtanDown ^ 2) 1 5 = q11EdgeS005G022082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge8 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (-13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F01AtanH1 = N3.frac (37640441857993111307618179343839721623633140694440789705302596308331412364940282952874195042203) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_49aa59d3c39c20ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F01AtanH2 = N3.frac (298894235950410668858951511584141921826648975103482204536047545154221853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7f2326517ca4952c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13325732614169183209 : Int) * (298894235950410668858951511584141921826648975103482204536047545154221853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-3982984668191566622696977965586792597995220505712206453279195737554054686179377394988466277 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH2) = N3.frac (-3982984668191566622696977965586792597995220505712206453279195737554054686179377394988466277) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-3982984668191566622696977965586792597995220505712206453279195737554054686179377394988466277 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37640441857993111307618179343839721623633140694440789705302596308331412364940282952874195042203 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH2)) = N3.frac (37640441857993111307618179343839721623633140694440789705302596308331412364940282952874195042203) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37640441857993111307618179343839721623633140694440789705302596308331412364940282952874195042203 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37640441857993111307618179343839721623633140694440789705302596308331412364940282952874195042203 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH2)) = q11EdgeS005G022082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F01AtanDown ^ 2) 1 4 q11EdgeS005G022082F01AtanH2 q11EdgeS005G022082F01AtanH1 q11EdgeS005G022082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8d83e225c5b352b1 : q11EdgeS005G022082F01AtanH0 = N3.frac (8532495380443000606718498648731338941534424178265564180842702990119336475980633030373915129061438326586586200356850413) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanH0_exact : hsum (-q11EdgeS005G022082F01AtanDown ^ 2) 0 6 = q11EdgeS005G022082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge8 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (-13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F01AtanH0 = N3.frac (8532495380443000606718498648731338941534424178265564180842702990119336475980633030373915129061438326586586200356850413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8d83e225c5b352b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F01AtanH1 = N3.frac (37640441857993111307618179343839721623633140694440789705302596308331412364940282952874195042203) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_49aa59d3c39c20ae
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13325732614169183209 : Int) * (37640441857993111307618179343839721623633140694440789705302596308331412364940282952874195042203 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-501586463678797690680972956012423128156857494609113184849300237627645159231642660486906762076216875599173793969427 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH1) = N3.frac (-501586463678797690680972956012423128156857494609113184849300237627645159231642660486906762076216875599173793969427) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-501586463678797690680972956012423128156857494609113184849300237627645159231642660486906762076216875599173793969427 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532495380443000606718498648731338941534424178265564180842702990119336475980633030373915129061438326586586200356850413 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH1)) = N3.frac (8532495380443000606718498648731338941534424178265564180842702990119336475980633030373915129061438326586586200356850413) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532495380443000606718498648731338941534424178265564180842702990119336475980633030373915129061438326586586200356850413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532495380443000606718498648731338941534424178265564180842702990119336475980633030373915129061438326586586200356850413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082F01AtanDown ^ 2)) * q11EdgeS005G022082F01AtanH1)) = q11EdgeS005G022082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F01AtanDown ^ 2) 0 5 q11EdgeS005G022082F01AtanH1 q11EdgeS005G022082F01AtanH0 q11EdgeS005G022082F01AtanH1_exact hBridge33
theorem q11EdgeS005G022082F01AtanP0_exact : (q11EdgeS005G022082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G022082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_68dc74d6466512e9 : q11EdgeS005G022082F01AtanP1 = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanP1_exact : (q11EdgeS005G022082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G022082F01AtanP1 = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_68dc74d6466512e9
  have hBridge2 : q11EdgeS005G022082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge10 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13325732614169183209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F01AtanP0 * (q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13325732614169183209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (13325732614169183209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F01AtanP0 * (q11EdgeS005G022082F01AtanDown ^ 2)) = q11EdgeS005G022082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01AtanDown ^ 2) 0 q11EdgeS005G022082F01AtanP0 q11EdgeS005G022082F01AtanP1 q11EdgeS005G022082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5888f6dc130db593 : q11EdgeS005G022082F01AtanP2 = N3.frac (177575149704332253407853579610207537681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanP2_exact : (q11EdgeS005G022082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G022082F01AtanP2 = N3.frac (177575149704332253407853579610207537681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5888f6dc130db593
  have hBridge2 : q11EdgeS005G022082F01AtanP1 = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_68dc74d6466512e9
  have hBridge3 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge10 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13325732614169183209 : Int) * (13325732614169183209 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (177575149704332253407853579610207537681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F01AtanP1 * (q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (177575149704332253407853579610207537681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177575149704332253407853579610207537681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (177575149704332253407853579610207537681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F01AtanP1 * (q11EdgeS005G022082F01AtanDown ^ 2)) = q11EdgeS005G022082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01AtanDown ^ 2) 1 q11EdgeS005G022082F01AtanP1 q11EdgeS005G022082F01AtanP2 q11EdgeS005G022082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e674450c2b5798ba : q11EdgeS005G022082F01AtanP3 = N3.frac (2366318963880995499994781421382129846584927508514859998329) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanP3_exact : (q11EdgeS005G022082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G022082F01AtanP3 = N3.frac (2366318963880995499994781421382129846584927508514859998329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e674450c2b5798ba
  have hBridge2 : q11EdgeS005G022082F01AtanP2 = N3.frac (177575149704332253407853579610207537681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5888f6dc130db593
  have hBridge3 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge10 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177575149704332253407853579610207537681 : Int) * (13325732614169183209 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2366318963880995499994781421382129846584927508514859998329 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F01AtanP2 * (q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (2366318963880995499994781421382129846584927508514859998329) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2366318963880995499994781421382129846584927508514859998329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2366318963880995499994781421382129846584927508514859998329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F01AtanP2 * (q11EdgeS005G022082F01AtanDown ^ 2)) = q11EdgeS005G022082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01AtanDown ^ 2) 2 q11EdgeS005G022082F01AtanP2 q11EdgeS005G022082F01AtanP3 q11EdgeS005G022082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9e9fde37b310c57d : q11EdgeS005G022082F01AtanP4 = N3.frac (31532933792516011184894637529516801257542594963742148310299659640709034857761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanP4_exact : (q11EdgeS005G022082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G022082F01AtanP4 = N3.frac (31532933792516011184894637529516801257542594963742148310299659640709034857761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9e9fde37b310c57d
  have hBridge2 : q11EdgeS005G022082F01AtanP3 = N3.frac (2366318963880995499994781421382129846584927508514859998329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e674450c2b5798ba
  have hBridge3 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge10 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2366318963880995499994781421382129846584927508514859998329 : Int) * (13325732614169183209 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (31532933792516011184894637529516801257542594963742148310299659640709034857761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F01AtanP3 * (q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (31532933792516011184894637529516801257542594963742148310299659640709034857761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31532933792516011184894637529516801257542594963742148310299659640709034857761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (31532933792516011184894637529516801257542594963742148310299659640709034857761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F01AtanP3 * (q11EdgeS005G022082F01AtanDown ^ 2)) = q11EdgeS005G022082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01AtanDown ^ 2) 3 q11EdgeS005G022082F01AtanP3 q11EdgeS005G022082F01AtanP4 q11EdgeS005G022082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_94fd9b29d944b180 : q11EdgeS005G022082F01AtanP5 = N3.frac (420199444259368162291941654436930793282727055858697184895138301886986332058151550269782864535049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanP5_exact : (q11EdgeS005G022082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G022082F01AtanP5 = N3.frac (420199444259368162291941654436930793282727055858697184895138301886986332058151550269782864535049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_94fd9b29d944b180
  have hBridge2 : q11EdgeS005G022082F01AtanP4 = N3.frac (31532933792516011184894637529516801257542594963742148310299659640709034857761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9e9fde37b310c57d
  have hBridge3 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge10 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31532933792516011184894637529516801257542594963742148310299659640709034857761 : Int) * (13325732614169183209 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (420199444259368162291941654436930793282727055858697184895138301886986332058151550269782864535049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F01AtanP4 * (q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (420199444259368162291941654436930793282727055858697184895138301886986332058151550269782864535049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420199444259368162291941654436930793282727055858697184895138301886986332058151550269782864535049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (420199444259368162291941654436930793282727055858697184895138301886986332058151550269782864535049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F01AtanP4 * (q11EdgeS005G022082F01AtanDown ^ 2)) = q11EdgeS005G022082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01AtanDown ^ 2) 4 q11EdgeS005G022082F01AtanP4 q11EdgeS005G022082F01AtanP5 q11EdgeS005G022082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0f8faeaa8522c22a : q11EdgeS005G022082F01AtanP6 = N3.frac (5599465438822828085686788427924309962046937090834928259888429279795817333691594960981443670516013086143337882792241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanP6_exact : (q11EdgeS005G022082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G022082F01AtanP6 = N3.frac (5599465438822828085686788427924309962046937090834928259888429279795817333691594960981443670516013086143337882792241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0f8faeaa8522c22a
  have hBridge2 : q11EdgeS005G022082F01AtanP5 = N3.frac (420199444259368162291941654436930793282727055858697184895138301886986332058151550269782864535049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_94fd9b29d944b180
  have hBridge3 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3650442797 : Int) * (-3650442797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13325732614169183209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F01AtanDown ^ 2) = (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanDown) := pow_two q11EdgeS005G022082F01AtanDown
  have hBridge10 : (q11EdgeS005G022082F01AtanDown ^ 2) = N3.frac (13325732614169183209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420199444259368162291941654436930793282727055858697184895138301886986332058151550269782864535049 : Int) * (13325732614169183209 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5599465438822828085686788427924309962046937090834928259888429279795817333691594960981443670516013086143337882792241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F01AtanP5 * (q11EdgeS005G022082F01AtanDown ^ 2)) = N3.frac (5599465438822828085686788427924309962046937090834928259888429279795817333691594960981443670516013086143337882792241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5599465438822828085686788427924309962046937090834928259888429279795817333691594960981443670516013086143337882792241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5599465438822828085686788427924309962046937090834928259888429279795817333691594960981443670516013086143337882792241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F01AtanP5 * (q11EdgeS005G022082F01AtanDown ^ 2)) = q11EdgeS005G022082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F01AtanDown ^ 2) 5 q11EdgeS005G022082F01AtanP5 q11EdgeS005G022082F01AtanP6 q11EdgeS005G022082F01AtanP5_exact hBridge19
def q11EdgeS005G022082F01AtanSeries : QI := ⟨((-30594589605098433221087776091239465612268294349614914631675951913177949564425277890105309283252996141032257226982492875030247488401977720490499197288453 : Rat) / (45045 * 2 ^ 494)), ((-30594589603003044399590315245751663058412098004692678605568528726930434586056221011466388321499002124308826358583494780542757604421142919314205426925563 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G022082F01AtanShifted : QI := ⟨((98953739618536111802280988600070299663863745220374002054729089469327430386371343636822287918205600802990183075592757270155660277772646240755490404790732146489140121867 : Rat) / (4295825958251953125 * 2 ^ 494)), ((19790747923747188730539078984117681497274732178812000644131846411613559062702212940489204051830867548482598772775208026494066622070600618595960027250169601536323130929 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G022082F01AtanPositive : QI := ⟨((49235522520826264129497319867352665123193862890631960016229748523662404345603138950458036383351844981077361669999842060511516471869812663938829332255647526119078455759 : Rat) / (859165191650390625 * 2 ^ 494)), ((246177612604331152498999592871726619923343167995721060436472991483117571229299562108900827304388714519483987797755110319879242724057262057295999002617053029378663444213 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G022082F01AtanValue : QI := ⟨((1231923801757 : Rat) / 1099511627776), ((1231923801759 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_591ec882698234ae : q11EdgeS005G022082F01AtanSeries.lo = N3.frac (-30594589605098433221087776091239465612268294349614914631675951913177949564425277890105309283252996141032257226982492875030247488401977720490499197288453) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77cef70b90590b65 : q11EdgeS005G022082F01AtanSeries.hi = N3.frac (-30594589603003044399590315245751663058412098004692678605568528726930434586056221011466388321499002124308826358583494780542757604421142919314205426925563) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanSeries_exact : atser q11EdgeS005G022082F01AtanRatio = q11EdgeS005G022082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082F01AtanRatio q11EdgeS005G022082F01AtanDown q11EdgeS005G022082F01AtanUp q11EdgeS005G022082F01AtanH0 q11EdgeS005G022082F01AtanP6 q11EdgeS005G022082F01AtanSeries
    q11EdgeS005G022082F01AtanDown_exact q11EdgeS005G022082F01AtanUp_exact q11EdgeS005G022082F01AtanH0_exact q11EdgeS005G022082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F01AtanDown = N3.frac (-3650442797) (274877906944) := by simp only [q11EdgeS005G022082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082F01AtanUp = N3.frac (-14601771187) (1099511627776) := by simp only [q11EdgeS005G022082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082F01AtanH0 = N3.frac (8532495380443000606718498648731338941534424178265564180842702990119336475980633030373915129061438326586586200356850413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8d83e225c5b352b1
  have hBridge7 : q11EdgeS005G022082F01AtanP6 = N3.frac (5599465438822828085686788427924309962046937090834928259888429279795817333691594960981443670516013086143337882792241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0f8faeaa8522c22a
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-3650442797 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-3650442797 : Int) * (8532495380443000606718498648731338941534424178265564180842702990119336475980633030373915129061438326586586200356850413 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-31147386301973926233862173198915549427289942869092172717098450520291494009162865357228740699571652909747737191912263419742325161 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanH0) = N3.frac (-31147386301973926233862173198915549427289942869092172717098450520291494009162865357228740699571652909747737191912263419742325161) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G022082F01AtanDown) = N3.frac (3650442797) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3650442797) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3650442797 : Int) * (5599465438822828085686788427924309962046937090834928259888429279795817333691594960981443670516013086143337882792241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (20440528278201236944564635614779250962149584879150498582321460688074539016502228244756207097696421243469688283776166405938077 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G022082F01AtanDown) * q11EdgeS005G022082F01AtanP6) = N3.frac (20440528278201236944564635614779250962149584879150498582321460688074539016502228244756207097696421243469688283776166405938077) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (20440528278201236944564635614779250962149584879150498582321460688074539016502228244756207097696421243469688283776166405938077 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (20440528278201236944564635614779250962149584879150498582321460688074539016502228244756207097696421243469688283776166405938077 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G022082F01AtanDown) * q11EdgeS005G022082F01AtanP6) / (13 : Rat)) = N3.frac (20440528278201236944564635614779250962149584879150498582321460688074539016502228244756207097696421243469688283776166405938077) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-31147386301973926233862173198915549427289942869092172717098450520291494009162865357228740699571652909747737191912263419742325161 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (20440528278201236944564635614779250962149584879150498582321460688074539016502228244756207097696421243469688283776166405938077 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-30594589605098433221087776091239465612268294349614914631675951913177949564425277890105309283252996141032257226982492875030247488401977720490499197288453 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanH0) - (((-q11EdgeS005G022082F01AtanDown) * q11EdgeS005G022082F01AtanP6) / (13 : Rat))) = N3.frac (-30594589605098433221087776091239465612268294349614914631675951913177949564425277890105309283252996141032257226982492875030247488401977720490499197288453) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-31147386301973926233862173198915549427289942869092172717098450520291494009162865357228740699571652909747737191912263419742325161 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (20440528278201236944564635614779250962149584879150498582321460688074539016502228244756207097696421243469688283776166405938077 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-30594589605098433221087634438378497677696268516690104211466784216554737051470102402382740926697611780590521066467305838831030243462171151657306046414843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanH0) + (((-q11EdgeS005G022082F01AtanDown) * q11EdgeS005G022082F01AtanP6) / (13 : Rat))) = N3.frac (-30594589605098433221087634438378497677696268516690104211466784216554737051470102402382740926697611780590521066467305838831030243462171151657306046414843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-14601771187 : Int) * 274877906944 - (-3650442797 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G022082F01AtanUp - q11EdgeS005G022082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-30594589605098433221087634438378497677696268516690104211466784216554737051470102402382740926697611780590521066467305838831030243462171151657306046414843 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-30594589603003044399590315245751663058412098004692678605568528726930434586056221011466388321499002124308826358583494780542757604421142919314205426925563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanH0) + (((-q11EdgeS005G022082F01AtanDown) * q11EdgeS005G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G022082F01AtanUp - q11EdgeS005G022082F01AtanDown)) = N3.frac (-30594589603003044399590315245751663058412098004692678605568528726930434586056221011466388321499002124308826358583494780542757604421142919314205426925563) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G022082F01AtanSeries.lo = N3.frac (-30594589605098433221087776091239465612268294349614914631675951913177949564425277890105309283252996141032257226982492875030247488401977720490499197288453) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_591ec882698234ae
  have hBridge53 : q11EdgeS005G022082F01AtanSeries.hi = N3.frac (-30594589603003044399590315245751663058412098004692678605568528726930434586056221011466388321499002124308826358583494780542757604421142919314205426925563) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_77cef70b90590b65
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-30594589605098433221087776091239465612268294349614914631675951913177949564425277890105309283252996141032257226982492875030247488401977720490499197288453 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-30594589605098433221087776091239465612268294349614914631675951913177949564425277890105309283252996141032257226982492875030247488401977720490499197288453 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanH0) - (((-q11EdgeS005G022082F01AtanDown) * q11EdgeS005G022082F01AtanP6) / (13 : Rat))) = q11EdgeS005G022082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-30594589603003044399590315245751663058412098004692678605568528726930434586056221011466388321499002124308826358583494780542757604421142919314205426925563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-30594589603003044399590315245751663058412098004692678605568528726930434586056221011466388321499002124308826358583494780542757604421142919314205426925563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G022082F01AtanDown * q11EdgeS005G022082F01AtanH0) + (((-q11EdgeS005G022082F01AtanDown) * q11EdgeS005G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G022082F01AtanUp - q11EdgeS005G022082F01AtanDown)) = q11EdgeS005G022082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0b163ca74ed33051 : q11EdgeS005G022082F01AtanShifted.lo = N3.frac (98953739618536111802280988600070299663863745220374002054729089469327430386371343636822287918205600802990183075592757270155660277772646240755490404790732146489140121867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_106ebc57b4c80559 : q11EdgeS005G022082F01AtanShifted.hi = N3.frac (19790747923747188730539078984117681497274732178812000644131846411613559062702212940489204051830867548482598772775208026494066622070600618595960027250169601536323130929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanShifted_exact : atanS q11EdgeS005G022082F01AtanReduced = q11EdgeS005G022082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082F01AtanReduced q11EdgeS005G022082F01AtanRatio q11EdgeS005G022082F01AtanIndex q11EdgeS005G022082F01AtanSeries q11EdgeS005G022082F01AtanShifted
    q11EdgeS005G022082F01AtanIndex_exact q11EdgeS005G022082F01AtanRatio_exact q11EdgeS005G022082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082F01AtanSeries.lo = N3.frac (-30594589605098433221087776091239465612268294349614914631675951913177949564425277890105309283252996141032257226982492875030247488401977720490499197288453) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_591ec882698234ae
  have hBridge9 : q11EdgeS005G022082F01AtanSeries.hi = N3.frac (-30594589603003044399590315245751663058412098004692678605568528726930434586056221011466388321499002124308826358583494780542757604421142919314205426925563) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_77cef70b90590b65
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-30594589605098433221087776091239465612268294349614914631675951913177949564425277890105309283252996141032257226982492875030247488401977720490499197288453 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (98953739618536111802280988600070299663863745220374002054729089469327430386371343636822287918205600802990183075592757270155660277772646240755490404790732146489140121867 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G022082F01AtanSeries.lo) = N3.frac (98953739618536111802280988600070299663863745220374002054729089469327430386371343636822287918205600802990183075592757270155660277772646240755490404790732146489140121867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-30594589603003044399590315245751663058412098004692678605568528726930434586056221011466388321499002124308826358583494780542757604421142919314205426925563 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (19790747923747188730539078984117681497274732178812000644131846411613559062702212940489204051830867548482598772775208026494066622070600618595960027250169601536323130929 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G022082F01AtanSeries.hi) = N3.frac (19790747923747188730539078984117681497274732178812000644131846411613559062702212940489204051830867548482598772775208026494066622070600618595960027250169601536323130929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082F01AtanShifted.lo = N3.frac (98953739618536111802280988600070299663863745220374002054729089469327430386371343636822287918205600802990183075592757270155660277772646240755490404790732146489140121867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b163ca74ed33051
  have hBridge21 : q11EdgeS005G022082F01AtanShifted.hi = N3.frac (19790747923747188730539078984117681497274732178812000644131846411613559062702212940489204051830867548482598772775208026494066622070600618595960027250169601536323130929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_106ebc57b4c80559
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (98953739618536111802280988600070299663863745220374002054729089469327430386371343636822287918205600802990183075592757270155660277772646240755490404790732146489140121867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (98953739618536111802280988600070299663863745220374002054729089469327430386371343636822287918205600802990183075592757270155660277772646240755490404790732146489140121867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G022082F01AtanSeries.lo) = q11EdgeS005G022082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (19790747923747188730539078984117681497274732178812000644131846411613559062702212940489204051830867548482598772775208026494066622070600618595960027250169601536323130929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (19790747923747188730539078984117681497274732178812000644131846411613559062702212940489204051830867548482598772775208026494066622070600618595960027250169601536323130929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G022082F01AtanSeries.hi) = q11EdgeS005G022082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c35720367837b59 : q11EdgeS005G022082F01AtanPositive.lo = N3.frac (49235522520826264129497319867352665123193862890631960016229748523662404345603138950458036383351844981077361669999842060511516471869812663938829332255647526119078455759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_116a4bb4e6cd2ada : q11EdgeS005G022082F01AtanPositive.hi = N3.frac (246177612604331152498999592871726619923343167995721060436472991483117571229299562108900827304388714519483987797755110319879242724057262057295999002617053029378663444213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F01AtanPositive_exact : atanP q11EdgeS005G022082F01AtanMagnitude = q11EdgeS005G022082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082F01AtanMagnitude q11EdgeS005G022082F01AtanReduced q11EdgeS005G022082F01AtanShifted q11EdgeS005G022082F01AtanPositive
    q11EdgeS005G022082F01AtanReduced_exact q11EdgeS005G022082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F01AtanMagnitude = N3.frac (3231345063637151576981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1562385095287500000000 < (3231345063637151576981 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G022082F01AtanShifted.lo = N3.frac (98953739618536111802280988600070299663863745220374002054729089469327430386371343636822287918205600802990183075592757270155660277772646240755490404790732146489140121867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b163ca74ed33051
  have hBridge24 : q11EdgeS005G022082F01AtanShifted.hi = N3.frac (19790747923747188730539078984117681497274732178812000644131846411613559062702212940489204051830867548482598772775208026494066622070600618595960027250169601536323130929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_106ebc57b4c80559
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (19790747923747188730539078984117681497274732178812000644131846411613559062702212940489204051830867548482598772775208026494066622070600618595960027250169601536323130929 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (49235522520826264129497319867352665123193862890631960016229748523662404345603138950458036383351844981077361669999842060511516471869812663938829332255647526119078455759 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082F01AtanShifted.hi) = N3.frac (49235522520826264129497319867352665123193862890631960016229748523662404345603138950458036383351844981077361669999842060511516471869812663938829332255647526119078455759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (98953739618536111802280988600070299663863745220374002054729089469327430386371343636822287918205600802990183075592757270155660277772646240755490404790732146489140121867 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (246177612604331152498999592871726619923343167995721060436472991483117571229299562108900827304388714519483987797755110319879242724057262057295999002617053029378663444213 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082F01AtanShifted.lo) = N3.frac (246177612604331152498999592871726619923343167995721060436472991483117571229299562108900827304388714519483987797755110319879242724057262057295999002617053029378663444213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G022082F01AtanPositive.lo = N3.frac (49235522520826264129497319867352665123193862890631960016229748523662404345603138950458036383351844981077361669999842060511516471869812663938829332255647526119078455759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c35720367837b59
  have hBridge46 : q11EdgeS005G022082F01AtanPositive.hi = N3.frac (246177612604331152498999592871726619923343167995721060436472991483117571229299562108900827304388714519483987797755110319879242724057262057295999002617053029378663444213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_116a4bb4e6cd2ada
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (49235522520826264129497319867352665123193862890631960016229748523662404345603138950458036383351844981077361669999842060511516471869812663938829332255647526119078455759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (49235522520826264129497319867352665123193862890631960016229748523662404345603138950458036383351844981077361669999842060511516471869812663938829332255647526119078455759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082F01AtanShifted.hi) = q11EdgeS005G022082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (246177612604331152498999592871726619923343167995721060436472991483117571229299562108900827304388714519483987797755110319879242724057262057295999002617053029378663444213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (246177612604331152498999592871726619923343167995721060436472991483117571229299562108900827304388714519483987797755110319879242724057262057295999002617053029378663444213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082F01AtanShifted.lo) = q11EdgeS005G022082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G022082F01AtanValue_exact : atanI q11EdgeS005G022082F01AtanArgument = q11EdgeS005G022082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082F01AtanArgument q11EdgeS005G022082F01AtanMagnitude q11EdgeS005G022082F01AtanPositive q11EdgeS005G022082F01AtanValue
    q11EdgeS005G022082F01AtanMagnitude_exact q11EdgeS005G022082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F01AtanArgument = N3.frac (3231345063637151576981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562385095287500000000 ≤ (3231345063637151576981 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G022082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F01AtanPositive.lo = N3.frac (49235522520826264129497319867352665123193862890631960016229748523662404345603138950458036383351844981077361669999842060511516471869812663938829332255647526119078455759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c35720367837b59
  have hBridge10 : q11EdgeS005G022082F01AtanPositive.hi = N3.frac (246177612604331152498999592871726619923343167995721060436472991483117571229299562108900827304388714519483987797755110319879242724057262057295999002617053029378663444213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_116a4bb4e6cd2ada
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1231923801757 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (49235522520826264129497319867352665123193862890631960016229748523662404345603138950458036383351844981077361669999842060511516471869812663938829332255647526119078455759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37722056619818772196278741569207879711468805671408444856434895106545581389445765388688772685767908811789882332530597898716677924725561508231811272895428900630491561984 rfl
  have hInt13 : (49235522520826264129497319867352665123193862890631960016229748523662404345603138950458036383351844981077361669999842060511516471869812663938829332255647526119078455759 : Int) * 1099511627776 < ((1231923801757 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6221431957988687198278773185802487864295445371198938109330956532930940477784341598285973693136777388489618952583077516385026470422419995400014032704571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS005G022082F01AtanPositive.lo) = N3.frac (1231923801757) 1099511627776 := root129_rdn_cert (1231923801757 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1231923801759 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (246177612604331152498999592871726619923343167995721060436472991483117571229299562108900827304388714519483987797755110319879242724057262057295999002617053029378663444213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188610284548600014050662226382967749041878242624706327080215107210115296726519276410976751110391964310014283590329995801408284881408866441237624084246193429902197260287 rfl
  have hInt17 : (246177612604331152498999592871726619923343167995721060436472991483117571229299562108900827304388714519483987797755110319879242724057262057295999002617053029378663444213 : Int) * 1099511627776 ≤ (1231923801759 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31107158340437282922125347392084088836943012588330587748614150987267312609631258523896980784131466691383222835238381274100237094331041076921502443753806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS005G022082F01AtanPositive.hi) = N3.frac (1231923801759) 1099511627776 := root129_rup_cert (1231923801759 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G022082F01AtanValue.lo = N3.frac (1231923801757) (1099511627776) := by simp only [q11EdgeS005G022082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G022082F01AtanValue.hi = N3.frac (1231923801759) (1099511627776) := by simp only [q11EdgeS005G022082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1231923801757 : Int) * 1099511627776 = (1231923801757 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G022082F01AtanPositive.lo) = q11EdgeS005G022082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1231923801759 : Int) * 1099511627776 = (1231923801759 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G022082F01AtanPositive.hi) = q11EdgeS005G022082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G022082F01 : EV := ⟨⟨((227474468667 : Rat) / 549755813888), ((454948937339 : Rat) / 1099511627776)⟩, ⟨((189395045127 : Rat) / 274877906944), ((757580180509 : Rat) / 1099511627776)⟩, ⟨((1231923801757 : Rat) / 1099511627776), ((1231923801759 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G022082F01AtU_exact : edge q11EdgeS005G022082F01U q11EdgeS005G022082Y = q11EdgeS005G022082F01 := by
  refine q11Edge082_exact q11EdgeS005G022082F01U q11EdgeS005G022082Y q11EdgeS005G022082F01LogArgument q11EdgeS005G022082F01AtanArgument q11EdgeS005G022082F01LogValue q11EdgeS005G022082F01AtanValue q11EdgeS005G022082F01
    q11EdgeS005G022082F01LogArgument_exact q11EdgeS005G022082F01AtanArgument_exact q11EdgeS005G022082F01LogValue_exact q11EdgeS005G022082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F01U = N3.frac (3231345063637151576981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1802050350894318845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1802050350894318845000 ≤ (3231345063637151576981 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G022082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082F01LogValue.lo = N3.frac (189395045127) (137438953472) := by simp only [q11EdgeS005G022082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082F01LogValue.hi = N3.frac (757580180509) (549755813888) := by simp only [q11EdgeS005G022082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (189395045127 : Int) * (274877906944 : Int) = (189395045127 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.lo) = N3.frac (189395045127) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (757580180509 : Int) * (1099511627776 : Int) = (757580180509 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.hi) = N3.frac (757580180509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082F01AtanValue.lo = N3.frac (1231923801757) (1099511627776) := by simp only [q11EdgeS005G022082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082F01AtanValue.hi = N3.frac (1231923801759) (1099511627776) := by simp only [q11EdgeS005G022082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((189395045127 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-85482861817 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.lo) - (1 : Rat)) = N3.frac (-85482861817) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3231345063637151576981 : Int) * (-85482861817 : Int) * (495343828661531122654175559680000 : Int) = (-276224623557939699682550461034477 : Int) * 1802050350894318845000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.lo) - (1 : Rat))) = N3.frac (-276224623557939699682550461034477) (495343828661531122654175559680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (1231923801757 : Int) * (12383595716538278066354388992 : Int) = (12029621164969060655750859375 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082F01AtanValue.lo) = N3.frac (12029621164969060655750859375) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-276224623557939699682550461034477 : Int) * 12383595716538278066354388992 + (12029621164969060655750859375 : Int) * 495343828661531122654175559680000) * (495343828661531122654175559680000 : Int) = (204960223040822726547483913965523 : Int) * 495343828661531122654175559680000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F01AtanValue.lo)) = N3.frac (204960223040822726547483913965523) (495343828661531122654175559680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((757580180509 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-341931447267 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.hi) - (1 : Rat)) = N3.frac (-341931447267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3231345063637151576981 : Int) * (-341931447267 : Int) * (1981375314646124490616702238720000 : Int) = (-1104898494228527453666564692560927 : Int) * 1802050350894318845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.hi) - (1 : Rat))) = N3.frac (-1104898494228527453666564692560927) (1981375314646124490616702238720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (1231923801759 : Int) * (12383595716538278066354388992 : Int) = (12029621164988590469441953125 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082F01AtanValue.hi) = N3.frac (12029621164988590469441953125) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1104898494228527453666564692560927 : Int) * 12383595716538278066354388992 + (12029621164988590469441953125 : Int) * 1981375314646124490616702238720000) * (1981375314646124490616702238720000 : Int) = (819840892169647021444147807439073 : Int) * 1981375314646124490616702238720000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F01AtanValue.hi)) = N3.frac (819840892169647021444147807439073) (1981375314646124490616702238720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (495343828661531122654175559680000 : Nat) := by decide +kernel
  have hInt79 : (454948937334 : Int) * 495343828661531122654175559680000 ≤ (204960223040822726547483913965523 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (204960223040822726547483913965523 : Int) * 1099511627776 < ((454948937334 : Int)+1) * 495343828661531122654175559680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F01AtanValue.lo))) = N3.frac (454948937334) 1099511627776 := root129_rdn_cert (454948937334 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1981375314646124490616702238720000 : Nat) := by decide +kernel
  have hInt83 : ((454948937339 : Int)-1) * 1981375314646124490616702238720000 < (819840892169647021444147807439073 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (819840892169647021444147807439073 : Int) * 1099511627776 ≤ (454948937339 : Int) * 1981375314646124490616702238720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F01AtanValue.hi))) = N3.frac (454948937339) 1099511627776 := root129_rup_cert (454948937339 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082F01.g.lo = N3.frac (227474468667) (549755813888) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (454948937334 : Int) * 549755813888 = (227474468667 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F01AtanValue.lo))) = q11EdgeS005G022082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082F01.g.hi = N3.frac (454948937339) (1099511627776) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (454948937339 : Int) * 1099511627776 = (454948937339 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F01AtanValue.hi))) = q11EdgeS005G022082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082F01.l.lo = N3.frac (189395045127) (274877906944) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (189395045127 : Int) * 274877906944 = (189395045127 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.lo) = q11EdgeS005G022082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082F01.l.hi = N3.frac (757580180509) (1099511627776) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (757580180509 : Int) * 1099511627776 = (757580180509 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F01LogValue.hi) = q11EdgeS005G022082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082F01.a.lo = N3.frac (1231923801757) (1099511627776) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1231923801757 : Int) * 1099511627776 = (1231923801757 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082F01AtanValue.lo = q11EdgeS005G022082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082F01.a.hi = N3.frac (1231923801759) (1099511627776) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1231923801759 : Int) * 1099511627776 = (1231923801759 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082F01AtanValue.hi = q11EdgeS005G022082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082F01_exact : edge (q11EdgeS005G022082X + frequencyEdge 1) q11EdgeS005G022082Y = q11EdgeS005G022082F01 := by
  rw [q11EdgeS005G022082F01U_exact]
  exact q11EdgeS005G022082F01AtU_exact

end Li2Lean.P0.Q11Data
end
