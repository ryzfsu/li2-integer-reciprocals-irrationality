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

def q11EdgeS005G022082E2U : Rat := ((-3075831164492964380519 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082E2LogArgument : Rat := ((11901784538442675759635259518692481426709361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082E2AtanArgument : Rat := ((-3075831164492964380519 : Rat) / 1562385095287500000000)
theorem q11EdgeS005G022082E2U_exact : q11EdgeS005G022082X - 2 = q11EdgeS005G022082E2U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 1 - (2 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (-3075831164492964380519 : Int) * 1802050350894318845000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X - (2 : Rat)) = N3.frac (-3075831164492964380519) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082E2U = N3.frac (-3075831164492964380519) (1802050350894318845000) := by simp only [q11EdgeS005G022082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3075831164492964380519 : Int) * 1802050350894318845000 = (-3075831164492964380519 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X - (2 : Rat)) = q11EdgeS005G022082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082E2LogArgument_exact : q11EdgeS005G022082E2U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082E2LogArgument := by
  have hBridge1 : q11EdgeS005G022082E2U = N3.frac (-3075831164492964380519) (1802050350894318845000) := by simp only [q11EdgeS005G022082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3075831164492964380519 : Int) * (-3075831164492964380519 : Int) * (3247385467158337676087497696522134025000000 : Int) = (9460737352466145304927603268692481426709361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E2U * q11EdgeS005G022082E2U) = N3.frac (9460737352466145304927603268692481426709361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2U ^ 2) = (q11EdgeS005G022082E2U * q11EdgeS005G022082E2U) := pow_two q11EdgeS005G022082E2U
  have hBridge8 : (q11EdgeS005G022082E2U ^ 2) = N3.frac (9460737352466145304927603268692481426709361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9460737352466145304927603268692481426709361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (11901784538442675759635259518692481426709361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082E2U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (11901784538442675759635259518692481426709361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082E2LogArgument = N3.frac (11901784538442675759635259518692481426709361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11901784538442675759635259518692481426709361 : Int) * 3247385467158337676087497696522134025000000 = (11901784538442675759635259518692481426709361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082E2U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082E2AtanArgument_exact : q11EdgeS005G022082E2U / q11EdgeS005G022082Y = q11EdgeS005G022082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G022082E2U = N3.frac (-3075831164492964380519) (1802050350894318845000) := by simp only [q11EdgeS005G022082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3075831164492964380519 : Int) * 360410070178863769 * (1562385095287500000000 : Int) = (-3075831164492964380519 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E2U / q11EdgeS005G022082Y) = N3.frac (-3075831164492964380519) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082E2AtanArgument = N3.frac (-3075831164492964380519) (1562385095287500000000) := by simp only [q11EdgeS005G022082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3075831164492964380519 : Int) * 1562385095287500000000 = (-3075831164492964380519 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082E2U / q11EdgeS005G022082Y) = q11EdgeS005G022082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082E2LogK : Int := 2
def q11EdgeS005G022082E2LogDown : Rat := ((1007437415703 : Rat) / 1099511627776)
def q11EdgeS005G022082E2LogUp : Rat := ((125929676963 : Rat) / 137438953472)
def q11EdgeS005G022082E2LogY : Rat := ((-92074212073 : Rat) / 2106949043479)
theorem q11EdgeS005G022082E2LogK_exact : logRed q11EdgeS005G022082E2LogArgument = q11EdgeS005G022082E2LogK := by
  have hBridge1 : q11EdgeS005G022082E2LogArgument = N3.frac (11901784538442675759635259518692481426709361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (278648390625071510929141533414749044604241 : Int) * 11901784538442675759635259518692481426709361 + (-1021256374010159290696098250195488106719167 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082E2LogArgument.num = (11901784538442675759635259518692481426709361 : Int) ∧ q11EdgeS005G022082E2LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (278648390625071510929141533414749044604241) (-1021256374010159290696098250195488106719167) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 11901784538442675759635259518692481426709361 := by decide +kernel
  have hInt6 : (11901784538442675759635259518692481426709361 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 11901784538442675759635259518692481426709361 = 143 := N3.log2 hInt5 hInt6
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
  have hInt21 : (11901784538442675759635259518692481426709361 : Int) * 1 * (12989541868633350704349990786088536100000000 : Int) = (11901784538442675759635259518692481426709361 : Int) * 3247385467158337676087497696522134025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082E2LogArgument / pow2z (2 : Int)) = N3.frac (11901784538442675759635259518692481426709361) (12989541868633350704349990786088536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (11901784538442675759635259518692481426709361 : Int) * 3 ≤ (4 : Int) * 12989541868633350704349990786088536100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G022082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (12989541868633350704349990786088536100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 12989541868633350704349990786088536100000000 ≤ (11901784538442675759635259518692481426709361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G022082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 141 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11901784538442675759635259518692481426709361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G022082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G022082E2LogDown_exact : rdn (q11EdgeS005G022082E2LogArgument / pow2z q11EdgeS005G022082E2LogK) = q11EdgeS005G022082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G022082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G022082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E2LogArgument = N3.frac (11901784538442675759635259518692481426709361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12989541868633350704349990786088536100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11901784538442675759635259518692481426709361 : Int) * 1 * (12989541868633350704349990786088536100000000 : Int) = (11901784538442675759635259518692481426709361 : Int) * 3247385467158337676087497696522134025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E2LogArgument / pow2z q11EdgeS005G022082E2LogK) = N3.frac (11901784538442675759635259518692481426709361) (12989541868633350704349990786088536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12989541868633350704349990786088536100000000 : Nat) := by decide +kernel
  have hInt17 : (1007437415703 : Int) * 12989541868633350704349990786088536100000000 ≤ (11901784538442675759635259518692481426709361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11901784538442675759635259518692481426709361 : Int) * 1099511627776 < ((1007437415703 : Int)+1) * 12989541868633350704349990786088536100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082E2LogArgument / pow2z q11EdgeS005G022082E2LogK)) = N3.frac (1007437415703) 1099511627776 := root129_rdn_cert (1007437415703 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082E2LogDown = N3.frac (1007437415703) (1099511627776) := by simp only [q11EdgeS005G022082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1007437415703 : Int) * 1099511627776 = (1007437415703 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082E2LogArgument / pow2z q11EdgeS005G022082E2LogK)) = q11EdgeS005G022082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082E2LogUp_exact : rup (q11EdgeS005G022082E2LogArgument / pow2z q11EdgeS005G022082E2LogK) = q11EdgeS005G022082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G022082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G022082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E2LogArgument = N3.frac (11901784538442675759635259518692481426709361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12989541868633350704349990786088536100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11901784538442675759635259518692481426709361 : Int) * 1 * (12989541868633350704349990786088536100000000 : Int) = (11901784538442675759635259518692481426709361 : Int) * 3247385467158337676087497696522134025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E2LogArgument / pow2z q11EdgeS005G022082E2LogK) = N3.frac (11901784538442675759635259518692481426709361) (12989541868633350704349990786088536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12989541868633350704349990786088536100000000 : Nat) := by decide +kernel
  have hInt17 : ((1007437415704 : Int)-1) * 12989541868633350704349990786088536100000000 < (11901784538442675759635259518692481426709361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11901784538442675759635259518692481426709361 : Int) * 1099511627776 ≤ (1007437415704 : Int) * 12989541868633350704349990786088536100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082E2LogArgument / pow2z q11EdgeS005G022082E2LogK)) = N3.frac (1007437415704) 1099511627776 := root129_rup_cert (1007437415704 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082E2LogUp = N3.frac (125929676963) (137438953472) := by simp only [q11EdgeS005G022082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1007437415704 : Int) * 137438953472 = (125929676963 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082E2LogArgument / pow2z q11EdgeS005G022082E2LogK)) = q11EdgeS005G022082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082E2LogY_exact : logCoordinate q11EdgeS005G022082E2LogDown = q11EdgeS005G022082E2LogY := by
  have hBridge1 : q11EdgeS005G022082E2LogDown = N3.frac (1007437415703) (1099511627776) := by simp only [q11EdgeS005G022082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1007437415703 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-92074212073 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082E2LogDown - (1 : Rat)) = N3.frac (-92074212073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1007437415703 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2106949043479 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082E2LogDown + (1 : Rat)) = N3.frac (2106949043479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-92074212073 : Int) * 1099511627776 * (2106949043479 : Int) = (-92074212073 : Int) * 1099511627776 * (2106949043479 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082E2LogDown - (1 : Rat)) / (q11EdgeS005G022082E2LogDown + (1 : Rat))) = N3.frac (-92074212073) (2106949043479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082E2LogDown = ((q11EdgeS005G022082E2LogDown - (1 : Rat)) / (q11EdgeS005G022082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082E2LogDown = N3.frac (-92074212073) (2106949043479) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-92074212073 : Int) * 2106949043479 = (-92074212073 : Int) * 2106949043479 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082E2LogDown = q11EdgeS005G022082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082E2LogH0 : Rat := ((853929880367986506843677866538343678050260530336575423089249565659090508883513041689549331522930732759601802124986167238320244 : Rat) / 853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495)
def q11EdgeS005G022082E2LogH1 : Rat := ((64152594273113106871282122437223665493275684555483306631265913484749228308611752365299152356379374981 : Rat) / 192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695)
def q11EdgeS005G022082E2LogH2 : Rat := ((8672659136177494894967396341356719515247440233246083902583613736667829375904 : Rat) / 43304137485975786278678649033309523651390441298143269282054190345051951784895)
def q11EdgeS005G022082E2LogH3 : Rat := ((279125094524712662948514806128359503453771907420665 : Rat) / 1950973291087450606999011852938459287298887101767619)
def q11EdgeS005G022082E2LogH4 : Rat := ((48907875934747577367273812 : Rat) / 439484192909890230209920659)
def q11EdgeS005G022082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082E2LogP1 : Rat := ((8477660528863778957329 : Rat) / 4439234271817073032423441)
def q11EdgeS005G022082E2LogP2 : Rat := ((71870728042654888327676233306548374402814241 : Rat) / 19706800920075258656555675282206659467665526280481)
def q11EdgeS005G022082E2LogP3 : Rat := ((609295634307918469632949293543309186896328359911542046134252522289 : Rat) / 87483106032274315714502321279413179093718063228572261175867051202125155121)
def q11EdgeS005G022082E2LogP4 : Rat := ((5165401549381259755557026370325487842370744526310634876467512028276283367447580752406081 : Rat) / 388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361)
def q11EdgeS005G022082E2LogP5 : Rat := ((43790520830921313817110876769511056445369854127511994373238816997242197641280529466038790203247621954179117649 : Rat) / 1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201)
def q11EdgeS005G022082E2LogP6 : Rat := ((371241169986688714445448958139742871221645268891445151192595955887593204006045956176243807133509509368440341215975066328958441799521 : Rat) / 7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641)
theorem q11EdgeS005G022082E2LogH6_exact : hsum (q11EdgeS005G022082E2LogY ^ 2) 6 0 = q11EdgeS005G022082E2LogH6 := by
  have hBridge1 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge8 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082E2LogH5_exact : hsum (q11EdgeS005G022082E2LogY ^ 2) 5 1 = q11EdgeS005G022082E2LogH5 := by
  have hBridge1 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge8 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477660528863778957329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4439234271817073032423441 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH6)) = q11EdgeS005G022082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 5 0 q11EdgeS005G022082E2LogH6 q11EdgeS005G022082E2LogH5 q11EdgeS005G022082E2LogH6_exact hBridge32
theorem q11EdgeS005G022082E2LogH4_exact : hsum (q11EdgeS005G022082E2LogY ^ 2) 4 2 = q11EdgeS005G022082E2LogH4 := by
  have hBridge1 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge8 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E2LogH4 = N3.frac (48907875934747577367273812) (439484192909890230209920659) := by simp only [q11EdgeS005G022082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48831576989987803356657851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477660528863778957329 : Int) * (1 : Int) * (48831576989987803356657851 : Int) = (8477660528863778957329 : Int) * 4439234271817073032423441 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH5) = N3.frac (8477660528863778957329) (48831576989987803356657851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48831576989987803356657851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (439484192909890230209920659 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48831576989987803356657851 + (8477660528863778957329 : Int) * 9) * (439484192909890230209920659 : Int) = (48907875934747577367273812 : Int) * 9 * 48831576989987803356657851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH5)) = N3.frac (48907875934747577367273812) (439484192909890230209920659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439484192909890230209920659 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (439484192909890230209920659 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48907875934747577367273812 : Int) * 439484192909890230209920659 = (48907875934747577367273812 : Int) * 439484192909890230209920659 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH5)) = q11EdgeS005G022082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 4 1 q11EdgeS005G022082E2LogH5 q11EdgeS005G022082E2LogH4 q11EdgeS005G022082E2LogH5_exact hBridge32
theorem q11EdgeS005G022082E2LogH3_exact : hsum (q11EdgeS005G022082E2LogY ^ 2) 3 3 = q11EdgeS005G022082E2LogH3 := by
  have hBridge1 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge8 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E2LogH3 = N3.frac (279125094524712662948514806128359503453771907420665) (1950973291087450606999011852938459287298887101767619) := by simp only [q11EdgeS005G022082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E2LogH4 = N3.frac (48907875934747577367273812) (439484192909890230209920659) := by simp only [q11EdgeS005G022082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (439484192909890230209920659 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1950973291087450606999011852938459287298887101767619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477660528863778957329 : Int) * (48907875934747577367273812 : Int) * (1950973291087450606999011852938459287298887101767619 : Int) = (414624369362576234370255708579605268216607168148 : Int) * 4439234271817073032423441 * 439484192909890230209920659 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH4) = N3.frac (414624369362576234370255708579605268216607168148) (1950973291087450606999011852938459287298887101767619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1950973291087450606999011852938459287298887101767619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1950973291087450606999011852938459287298887101767619 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1950973291087450606999011852938459287298887101767619 + (414624369362576234370255708579605268216607168148 : Int) * 7) * (1950973291087450606999011852938459287298887101767619 : Int) = (279125094524712662948514806128359503453771907420665 : Int) * 7 * 1950973291087450606999011852938459287298887101767619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH4)) = N3.frac (279125094524712662948514806128359503453771907420665) (1950973291087450606999011852938459287298887101767619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1950973291087450606999011852938459287298887101767619 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1950973291087450606999011852938459287298887101767619 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (279125094524712662948514806128359503453771907420665 : Int) * 1950973291087450606999011852938459287298887101767619 = (279125094524712662948514806128359503453771907420665 : Int) * 1950973291087450606999011852938459287298887101767619 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH4)) = q11EdgeS005G022082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 3 2 q11EdgeS005G022082E2LogH4 q11EdgeS005G022082E2LogH3 q11EdgeS005G022082E2LogH4_exact hBridge32
theorem q11EdgeS005G022082E2LogH2_exact : hsum (q11EdgeS005G022082E2LogY ^ 2) 2 4 = q11EdgeS005G022082E2LogH2 := by
  have hBridge1 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge8 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E2LogH2 = N3.frac (8672659136177494894967396341356719515247440233246083902583613736667829375904) (43304137485975786278678649033309523651390441298143269282054190345051951784895) := by simp only [q11EdgeS005G022082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E2LogH3 = N3.frac (279125094524712662948514806128359503453771907420665) (1950973291087450606999011852938459287298887101767619) := by simp only [q11EdgeS005G022082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1950973291087450606999011852938459287298887101767619 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8660827497195157255735729806661904730278088259628653856410838069010390356979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477660528863778957329 : Int) * (279125094524712662948514806128359503453771907420665 : Int) * (8660827497195157255735729806661904730278088259628653856410838069010390356979 : Int) = (2366327796467527846333306938962956993870394723486009234555133531487803785 : Int) * 4439234271817073032423441 * 1950973291087450606999011852938459287298887101767619 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH3) = N3.frac (2366327796467527846333306938962956993870394723486009234555133531487803785) (8660827497195157255735729806661904730278088259628653856410838069010390356979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8660827497195157255735729806661904730278088259628653856410838069010390356979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43304137485975786278678649033309523651390441298143269282054190345051951784895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8660827497195157255735729806661904730278088259628653856410838069010390356979 + (2366327796467527846333306938962956993870394723486009234555133531487803785 : Int) * 5) * (43304137485975786278678649033309523651390441298143269282054190345051951784895 : Int) = (8672659136177494894967396341356719515247440233246083902583613736667829375904 : Int) * 5 * 8660827497195157255735729806661904730278088259628653856410838069010390356979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH3)) = N3.frac (8672659136177494894967396341356719515247440233246083902583613736667829375904) (43304137485975786278678649033309523651390441298143269282054190345051951784895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43304137485975786278678649033309523651390441298143269282054190345051951784895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43304137485975786278678649033309523651390441298143269282054190345051951784895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8672659136177494894967396341356719515247440233246083902583613736667829375904 : Int) * 43304137485975786278678649033309523651390441298143269282054190345051951784895 = (8672659136177494894967396341356719515247440233246083902583613736667829375904 : Int) * 43304137485975786278678649033309523651390441298143269282054190345051951784895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH3)) = q11EdgeS005G022082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 2 3 q11EdgeS005G022082E2LogH3 q11EdgeS005G022082E2LogH2 q11EdgeS005G022082E2LogH3_exact hBridge32
theorem q11EdgeS005G022082E2LogH1_exact : hsum (q11EdgeS005G022082E2LogY ^ 2) 1 5 = q11EdgeS005G022082E2LogH1 := by
  have hBridge1 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge8 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E2LogH1 = N3.frac (64152594273113106871282122437223665493275684555483306631265913484749228308611752365299152356379374981) (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695) := by simp only [q11EdgeS005G022082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E2LogH2 = N3.frac (8672659136177494894967396341356719515247440233246083902583613736667829375904) (43304137485975786278678649033309523651390441298143269282054190345051951784895) := by simp only [q11EdgeS005G022082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43304137485975786278678649033309523651390441298143269282054190345051951784895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477660528863778957329 : Int) * (8672659136177494894967396341356719515247440233246083902583613736667829375904 : Int) * (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 : Int) = (73523860039061785738903824173101632983167514762557779053618846309393568430240034350448033916800416 : Int) * 4439234271817073032423441 * 43304137485975786278678649033309523651390441298143269282054190345051951784895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH2) = N3.frac (73523860039061785738903824173101632983167514762557779053618846309393568430240034350448033916800416) (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 + (73523860039061785738903824173101632983167514762557779053618846309393568430240034350448033916800416 : Int) * 3) * (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 : Int) = (64152594273113106871282122437223665493275684555483306631265913484749228308611752365299152356379374981 : Int) * 3 * 192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH2)) = N3.frac (64152594273113106871282122437223665493275684555483306631265913484749228308611752365299152356379374981) (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (64152594273113106871282122437223665493275684555483306631265913484749228308611752365299152356379374981 : Int) * 192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 = (64152594273113106871282122437223665493275684555483306631265913484749228308611752365299152356379374981 : Int) * 192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH2)) = q11EdgeS005G022082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 1 4 q11EdgeS005G022082E2LogH2 q11EdgeS005G022082E2LogH1 q11EdgeS005G022082E2LogH2_exact hBridge32
theorem q11EdgeS005G022082E2LogH0_exact : hsum (q11EdgeS005G022082E2LogY ^ 2) 0 6 = q11EdgeS005G022082E2LogH0 := by
  have hBridge1 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge8 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E2LogH0 = N3.frac (853929880367986506843677866538343678050260530336575423089249565659090508883513041689549331522930732759601802124986167238320244) (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495) := by simp only [q11EdgeS005G022082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E2LogH1 = N3.frac (64152594273113106871282122437223665493275684555483306631265913484749228308611752365299152356379374981) (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695) := by simp only [q11EdgeS005G022082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477660528863778957329 : Int) * (64152594273113106871282122437223665493275684555483306631265913484749228308611752365299152356379374981 : Int) * (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 : Int) = (543863916293383498793294042250274043992042094415545201856887764873141525031573464875657290533109267613295339910648889185749 : Int) * 4439234271817073032423441 * 192237211239222135256629655839151691580877551122162246556636883915319504220544536992846112967387723695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH1) = N3.frac (543863916293383498793294042250274043992042094415545201856887764873141525031573464875657290533109267613295339910648889185749) (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 + (543863916293383498793294042250274043992042094415545201856887764873141525031573464875657290533109267613295339910648889185749 : Int) * 1) * (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 : Int) = (853929880367986506843677866538343678050260530336575423089249565659090508883513041689549331522930732759601802124986167238320244 : Int) * 1 * 853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH1)) = N3.frac (853929880367986506843677866538343678050260530336575423089249565659090508883513041689549331522930732759601802124986167238320244) (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (853929880367986506843677866538343678050260530336575423089249565659090508883513041689549331522930732759601802124986167238320244 : Int) * 853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 = (853929880367986506843677866538343678050260530336575423089249565659090508883513041689549331522930732759601802124986167238320244 : Int) * 853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082E2LogY ^ 2) * q11EdgeS005G022082E2LogH1)) = q11EdgeS005G022082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 0 5 q11EdgeS005G022082E2LogH1 q11EdgeS005G022082E2LogH0 q11EdgeS005G022082E2LogH1_exact hBridge32
theorem q11EdgeS005G022082E2LogP0_exact : (q11EdgeS005G022082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082E2LogP0 := by
  have hBridge1 : q11EdgeS005G022082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082E2LogP1_exact : (q11EdgeS005G022082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082E2LogP1 := by
  have hBridge1 : q11EdgeS005G022082E2LogP1 = N3.frac (8477660528863778957329) (4439234271817073032423441) := by simp only [q11EdgeS005G022082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge10 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8477660528863778957329 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 1 * 4439234271817073032423441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E2LogP0 * (q11EdgeS005G022082E2LogY ^ 2)) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8477660528863778957329 : Int) * 4439234271817073032423441 = (8477660528863778957329 : Int) * 4439234271817073032423441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E2LogP0 * (q11EdgeS005G022082E2LogY ^ 2)) = q11EdgeS005G022082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 0 q11EdgeS005G022082E2LogP0 q11EdgeS005G022082E2LogP1 q11EdgeS005G022082E2LogP0_exact hBridge19
theorem q11EdgeS005G022082E2LogP2_exact : (q11EdgeS005G022082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082E2LogP2 := by
  have hBridge1 : q11EdgeS005G022082E2LogP2 = N3.frac (71870728042654888327676233306548374402814241) (19706800920075258656555675282206659467665526280481) := by simp only [q11EdgeS005G022082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E2LogP1 = N3.frac (8477660528863778957329) (4439234271817073032423441) := by simp only [q11EdgeS005G022082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge10 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge9.trans hBridge8
  have hInt11 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19706800920075258656555675282206659467665526280481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8477660528863778957329 : Int) * (8477660528863778957329 : Int) * (19706800920075258656555675282206659467665526280481 : Int) = (71870728042654888327676233306548374402814241 : Int) * 4439234271817073032423441 * 4439234271817073032423441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E2LogP1 * (q11EdgeS005G022082E2LogY ^ 2)) = N3.frac (71870728042654888327676233306548374402814241) (19706800920075258656555675282206659467665526280481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19706800920075258656555675282206659467665526280481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19706800920075258656555675282206659467665526280481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (71870728042654888327676233306548374402814241 : Int) * 19706800920075258656555675282206659467665526280481 = (71870728042654888327676233306548374402814241 : Int) * 19706800920075258656555675282206659467665526280481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E2LogP1 * (q11EdgeS005G022082E2LogY ^ 2)) = q11EdgeS005G022082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 1 q11EdgeS005G022082E2LogP1 q11EdgeS005G022082E2LogP2 q11EdgeS005G022082E2LogP1_exact hBridge19
theorem q11EdgeS005G022082E2LogP3_exact : (q11EdgeS005G022082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082E2LogP3 := by
  have hBridge1 : q11EdgeS005G022082E2LogP3 = N3.frac (609295634307918469632949293543309186896328359911542046134252522289) (87483106032274315714502321279413179093718063228572261175867051202125155121) := by simp only [q11EdgeS005G022082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E2LogP2 = N3.frac (71870728042654888327676233306548374402814241) (19706800920075258656555675282206659467665526280481) := by simp only [q11EdgeS005G022082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge10 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge9.trans hBridge8
  have hInt11 : (19706800920075258656555675282206659467665526280481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (87483106032274315714502321279413179093718063228572261175867051202125155121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (71870728042654888327676233306548374402814241 : Int) * (8477660528863778957329 : Int) * (87483106032274315714502321279413179093718063228572261175867051202125155121 : Int) = (609295634307918469632949293543309186896328359911542046134252522289 : Int) * 19706800920075258656555675282206659467665526280481 * 4439234271817073032423441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E2LogP2 * (q11EdgeS005G022082E2LogY ^ 2)) = N3.frac (609295634307918469632949293543309186896328359911542046134252522289) (87483106032274315714502321279413179093718063228572261175867051202125155121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87483106032274315714502321279413179093718063228572261175867051202125155121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (87483106032274315714502321279413179093718063228572261175867051202125155121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (609295634307918469632949293543309186896328359911542046134252522289 : Int) * 87483106032274315714502321279413179093718063228572261175867051202125155121 = (609295634307918469632949293543309186896328359911542046134252522289 : Int) * 87483106032274315714502321279413179093718063228572261175867051202125155121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E2LogP2 * (q11EdgeS005G022082E2LogY ^ 2)) = q11EdgeS005G022082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 2 q11EdgeS005G022082E2LogP2 q11EdgeS005G022082E2LogP3 q11EdgeS005G022082E2LogP2_exact hBridge19
theorem q11EdgeS005G022082E2LogP4_exact : (q11EdgeS005G022082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082E2LogP4 := by
  have hBridge1 : q11EdgeS005G022082E2LogP4 = N3.frac (5165401549381259755557026370325487842370744526310634876467512028276283367447580752406081) (388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361) := by simp only [q11EdgeS005G022082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E2LogP3 = N3.frac (609295634307918469632949293543309186896328359911542046134252522289) (87483106032274315714502321279413179093718063228572261175867051202125155121) := by simp only [q11EdgeS005G022082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge10 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge9.trans hBridge8
  have hInt11 : (87483106032274315714502321279413179093718063228572261175867051202125155121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (609295634307918469632949293543309186896328359911542046134252522289 : Int) * (8477660528863778957329 : Int) * (388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361 : Int) = (5165401549381259755557026370325487842370744526310634876467512028276283367447580752406081 : Int) * 87483106032274315714502321279413179093718063228572261175867051202125155121 * 4439234271817073032423441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E2LogP3 * (q11EdgeS005G022082E2LogY ^ 2)) = N3.frac (5165401549381259755557026370325487842370744526310634876467512028276283367447580752406081) (388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5165401549381259755557026370325487842370744526310634876467512028276283367447580752406081 : Int) * 388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361 = (5165401549381259755557026370325487842370744526310634876467512028276283367447580752406081 : Int) * 388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E2LogP3 * (q11EdgeS005G022082E2LogY ^ 2)) = q11EdgeS005G022082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 3 q11EdgeS005G022082E2LogP3 q11EdgeS005G022082E2LogP4 q11EdgeS005G022082E2LogP3_exact hBridge19
theorem q11EdgeS005G022082E2LogP5_exact : (q11EdgeS005G022082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082E2LogP5 := by
  have hBridge1 : q11EdgeS005G022082E2LogP5 = N3.frac (43790520830921313817110876769511056445369854127511994373238816997242197641280529466038790203247621954179117649) (1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201) := by simp only [q11EdgeS005G022082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E2LogP4 = N3.frac (5165401549381259755557026370325487842370744526310634876467512028276283367447580752406081) (388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361) := by simp only [q11EdgeS005G022082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge10 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge9.trans hBridge8
  have hInt11 : (388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5165401549381259755557026370325487842370744526310634876467512028276283367447580752406081 : Int) * (8477660528863778957329 : Int) * (1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201 : Int) = (43790520830921313817110876769511056445369854127511994373238816997242197641280529466038790203247621954179117649 : Int) * 388358002503479061124504355230609477941166769943762114255832088717817180243524317157264874681591361 * 4439234271817073032423441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E2LogP4 * (q11EdgeS005G022082E2LogY ^ 2)) = N3.frac (43790520830921313817110876769511056445369854127511994373238816997242197641280529466038790203247621954179117649) (1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43790520830921313817110876769511056445369854127511994373238816997242197641280529466038790203247621954179117649 : Int) * 1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201 = (43790520830921313817110876769511056445369854127511994373238816997242197641280529466038790203247621954179117649 : Int) * 1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E2LogP4 * (q11EdgeS005G022082E2LogY ^ 2)) = q11EdgeS005G022082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 4 q11EdgeS005G022082E2LogP4 q11EdgeS005G022082E2LogP5 q11EdgeS005G022082E2LogP4_exact hBridge19
theorem q11EdgeS005G022082E2LogP6_exact : (q11EdgeS005G022082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082E2LogP6 := by
  have hBridge1 : q11EdgeS005G022082E2LogP6 = N3.frac (371241169986688714445448958139742871221645268891445151192595955887593204006045956176243807133509509368440341215975066328958441799521) (7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641) := by simp only [q11EdgeS005G022082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E2LogP5 = N3.frac (43790520830921313817110876769511056445369854127511994373238816997242197641280529466038790203247621954179117649) (1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201) := by simp only [q11EdgeS005G022082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge10 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge9.trans hBridge8
  have hInt11 : (1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43790520830921313817110876769511056445369854127511994373238816997242197641280529466038790203247621954179117649 : Int) * (8477660528863778957329 : Int) * (7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641 : Int) = (371241169986688714445448958139742871221645268891445151192595955887593204006045956176243807133509509368440341215975066328958441799521 : Int) * 1724012154447864895646231459588067482840946440893252278560389248271146196683800945908431665115954794933310114717324279493201 * 4439234271817073032423441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E2LogP5 * (q11EdgeS005G022082E2LogY ^ 2)) = N3.frac (371241169986688714445448958139742871221645268891445151192595955887593204006045956176243807133509509368440341215975066328958441799521) (7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (371241169986688714445448958139742871221645268891445151192595955887593204006045956176243807133509509368440341215975066328958441799521 : Int) * 7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641 = (371241169986688714445448958139742871221645268891445151192595955887593204006045956176243807133509509368440341215975066328958441799521 : Int) * 7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E2LogP5 * (q11EdgeS005G022082E2LogY ^ 2)) = q11EdgeS005G022082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2LogY ^ 2) 5 q11EdgeS005G022082E2LogP5 q11EdgeS005G022082E2LogP6 q11EdgeS005G022082E2LogP5_exact hBridge19
def q11EdgeS005G022082E2LogPositive : QI := ⟨((714043823795 : Rat) / 549755813888), ((178510955949 : Rat) / 137438953472)⟩
theorem q11EdgeS005G022082E2LogPositive_exact : logPos q11EdgeS005G022082E2LogArgument q11EdgeS005G022082E2LogK = q11EdgeS005G022082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082E2LogArgument q11EdgeS005G022082E2LogK q11EdgeS005G022082E2LogDown q11EdgeS005G022082E2LogUp q11EdgeS005G022082E2LogY q11EdgeS005G022082E2LogH0 q11EdgeS005G022082E2LogP6 q11EdgeS005G022082E2LogPositive
    q11EdgeS005G022082E2LogDown_exact q11EdgeS005G022082E2LogUp_exact q11EdgeS005G022082E2LogY_exact q11EdgeS005G022082E2LogH0_exact q11EdgeS005G022082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E2LogDown = N3.frac (1007437415703) (1099511627776) := by simp only [q11EdgeS005G022082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082E2LogUp = N3.frac (125929676963) (137438953472) := by simp only [q11EdgeS005G022082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082E2LogY = N3.frac (-92074212073) (2106949043479) := by simp only [q11EdgeS005G022082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082E2LogH0 = N3.frac (853929880367986506843677866538343678050260530336575423089249565659090508883513041689549331522930732759601802124986167238320244) (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495) := by simp only [q11EdgeS005G022082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082E2LogP6 = N3.frac (371241169986688714445448958139742871221645268891445151192595955887593204006045956176243807133509509368440341215975066328958441799521) (7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641) := by simp only [q11EdgeS005G022082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1007437415703 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2106949043479 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-92074212073 : Int) * 1 < (0 : Int) * 2106949043479 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082E2LogY) = N3.frac (92074212073) (2106949043479) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-92074212073) (2106949043479))
  have hInt18 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-92074212073 : Int) * (853929880367986506843677866538343678050260530336575423089249565659090508883513041689549331522930732759601802124986167238320244 : Int) * (1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105 : Int) = (-78624920900473508911127261742947646198958523223111295574079265314918237535242070253784855378437708350596864855888958414492542878345105812 : Int) * 2106949043479 * 853386016451693123344884572496093404006268488242159877887392677894217367358481468224673674232397623491988506785075518349134495 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0) = N3.frac (-78624920900473508911127261742947646198958523223111295574079265314918237535242070253784855378437708350596864855888958414492542878345105812) (1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-78624920900473508911127261742947646198958523223111295574079265314918237535242070253784855378437708350596864855888958414492542878345105812 : Int) * (1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105 : Int) = (-157249841800947017822254523485895292397917046446222591148158530629836475070484140507569710756875416701193729711777916828985085756690211624 : Int) * 1 * 1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0)) = N3.frac (-157249841800947017822254523485895292397917046446222591148158530629836475070484140507569710756875416701193729711777916828985085756690211624) (1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16125100137872764818520200656242609908681387476262401641432159262464882804736431443861178980208749477483860780967852115408096305090405084204249226252970567866039 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92074212073 : Int) * (371241169986688714445448958139742871221645268891445151192595955887593204006045956176243807133509509368440341215975066328958441799521 : Int) * (16125100137872764818520200656242609908681387476262401641432159262464882804736431443861178980208749477483860780967852115408096305090405084204249226252970567866039 : Int) = (34181738215583019280886005961455584694551695075888030466354628909796409615206228543155536462563664790351956270368170952652761151452724303817033 : Int) * 2106949043479 * 7653293841054150766500176074305289009824977547193692332846030123487725173041031674335811076472197325872241449303550366496308130950214674688312524641 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) = N3.frac (34181738215583019280886005961455584694551695075888030466354628909796409615206228543155536462563664790351956270368170952652761151452724303817033) (16125100137872764818520200656242609908681387476262401641432159262464882804736431443861178980208749477483860780967852115408096305090405084204249226252970567866039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2106949043479 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-92074212073 : Int) * (-92074212073 : Int) * (4439234271817073032423441 : Int) = (8477660528863778957329 : Int) * 2106949043479 * 2106949043479 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) = N3.frac (8477660528863778957329) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082E2LogY ^ 2) = (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogY) := pow_two q11EdgeS005G022082E2LogY
  have hBridge39 : (q11EdgeS005G022082E2LogY ^ 2) = N3.frac (8477660528863778957329) (4439234271817073032423441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4439234271817073032423441 - (8477660528863778957329 : Int) * 1) * (4439234271817073032423441 : Int) = (4430756611288209253466112 : Int) * 1 * 4439234271817073032423441 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2)) = N3.frac (4430756611288209253466112) (4439234271817073032423441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16125100137872764818520200656242609908681387476262401641432159262464882804736431443861178980208749477483860780967852115408096305090405084204249226252970567866039 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4439234271817073032423441 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (16094305834938429181181139044714071142796286911706268864479730028621068094168712303274979014726776497811115140231347351788113750118713505851458810434735988277248 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4430756611288209253466112 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34181738215583019280886005961455584694551695075888030466354628909796409615206228543155536462563664790351956270368170952652761151452724303817033 : Int) * 4439234271817073032423441 * (16094305834938429181181139044714071142796286911706268864479730028621068094168712303274979014726776497811115140231347351788113750118713505851458810434735988277248 : Int) = (34181738215583019280886005961455584694551695075888030466354628909796409615206228543155536462563664790351956270368170952652761151452724303817033 : Int) * 16125100137872764818520200656242609908681387476262401641432159262464882804736431443861178980208749477483860780967852115408096305090405084204249226252970567866039 * (4430756611288209253466112 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2))) = N3.frac (34181738215583019280886005961455584694551695075888030466354628909796409615206228543155536462563664790351956270368170952652761151452724303817033) (16094305834938429181181139044714071142796286911706268864479730028621068094168712303274979014726776497811115140231347351788113750118713505851458810434735988277248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16094305834938429181181139044714071142796286911706268864479730028621068094168712303274979014726776497811115140231347351788113750118713505851458810434735988277248 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8047152917469214590590569522357035571398143455853134432239865014310534047084356151637489507363388248905557570115673675894056875059356752925729405217367994138624 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (34181738215583019280886005961455584694551695075888030466354628909796409615206228543155536462563664790351956270368170952652761151452724303817033 : Int) * (8047152917469214590590569522357035571398143455853134432239865014310534047084356151637489507363388248905557570115673675894056875059356752925729405217367994138624 : Int) = (34181738215583019280886005961455584694551695075888030466354628909796409615206228543155536462563664790351956270368170952652761151452724303817033 : Int) * 1 * 16094305834938429181181139044714071142796286911706268864479730028621068094168712303274979014726776497811115140231347351788113750118713505851458810434735988277248 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2)))) = N3.frac (34181738215583019280886005961455584694551695075888030466354628909796409615206228543155536462563664790351956270368170952652761151452724303817033) (8047152917469214590590569522357035571398143455853134432239865014310534047084356151637489507363388248905557570115673675894056875059356752925729405217367994138624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G022082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G022082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G022082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((125929676963 : Int) * 1099511627776 - (1007437415703 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082E2LogUp - q11EdgeS005G022082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1007437415703 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1007437415703 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1007437415703 : Int) = (1 : Int) * 1099511627776 * (1007437415703 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082E2LogUp - q11EdgeS005G022082E2LogDown) / q11EdgeS005G022082E2LogDown) = N3.frac (1) (1007437415703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8047152917469214590590569522357035571398143455853134432239865014310534047084356151637489507363388248905557570115673675894056875059356752925729405217367994138624 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-157249841800947017822254523485895292397917046446222591148158530629836475070484140507569710756875416701193729711777916828985085756690211624 : Int) * 8047152917469214590590569522357035571398143455853134432239865014310534047084356151637489507363388248905557570115673675894056875059356752925729405217367994138624 - (34181738215583019280886005961455584694551695075888030466354628909796409615206228543155536462563664790351956270368170952652761151452724303817033 : Int) * 1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105) * (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 : Int) = (-116122629363928506438287506541271183247317072786916921092640273868836834050370029374027434347606172476517414822009792546702127209323414073554851356497400928558093 : Int) * 1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105 * 8047152917469214590590569522357035571398143455853134432239865014310534047084356151637489507363388248905557570115673675894056875059356752925729405217367994138624 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2))))) = N3.frac (-116122629363928506438287506541271183247317072786916921092640273868836834050370029374027434347606172476517414822009792546702127209323414073554851356497400928558093) (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-116122629363928506438287506541271183247317072786916921092640273868836834050370029374027434347606172476517414822009792546702127209323414073554851356497400928558093 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960) * (126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000 : Int) = (164467965908812001471845299199961366711187141345799066565562239660808089928039372200420874609349908308291095669707736731874638185582657671962096618611490324617417297287566295939 : Int) * 1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2))))) + ((q11EdgeS005G022082E2LogK : Rat) * L2.lo)) = N3.frac (164467965908812001471845299199961366711187141345799066565562239660808089928039372200420874609349908308291095669707736731874638185582657671962096618611490324617417297287566295939) (126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8047152917469214590590569522357035571398143455853134432239865014310534047084356151637489507363388248905557570115673675894056875059356752925729405217367994138624 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-157249841800947017822254523485895292397917046446222591148158530629836475070484140507569710756875416701193729711777916828985085756690211624 : Int) * 8047152917469214590590569522357035571398143455853134432239865014310534047084356151637489507363388248905557570115673675894056875059356752925729405217367994138624 + (34181738215583019280886005961455584694551695075888030466354628909796409615206228543155536462563664790351956270368170952652761151452724303817033 : Int) * 1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105) * (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 : Int) = (-116122629363928495158313895398874820554935105506573971890580898825786780153342489141212261329550753235190382176000411730556557987826999698143671377098380668937203 : Int) * 1798040851081248983841546515048307829035248497821878112835833445962489630101262086373923730190862622369237964190476364818489037407773708105 * 8047152917469214590590569522357035571398143455853134432239865014310534047084356151637489507363388248905557570115673675894056875059356752925729405217367994138624 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2))))) = N3.frac (-116122629363928495158313895398874820554935105506573971890580898825786780153342489141212261329550753235190382176000411730556557987826999698143671377098380668937203) (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1007437415703 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-116122629363928495158313895398874820554935105506573971890580898825786780153342489141212261329550753235190382176000411730556557987826999698143671377098380668937203 : Int) * 1007437415703 + (1 : Int) * 1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960) * (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 : Int) = (-116122629362610517276327169745638310734656448826322724696233704162887050665587928935725488793350095375202229377945213848079379943828044964609649626915191312720883 : Int) * 1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 * 1007437415703 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2))))) + ((q11EdgeS005G022082E2LogUp - q11EdgeS005G022082E2LogDown) / q11EdgeS005G022082E2LogDown)) = N3.frac (-116122629362610517276327169745638310734656448826322724696233704162887050665587928935725488793350095375202229377945213848079379943828044964609649626915191312720883) (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-116122629362610517276327169745638310734656448826322724696233704162887050665587928935725488793350095375202229377945213848079379943828044964609649626915191312720883 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960) * (126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000 : Int) = (164467965908937694713404890231836758988671607126340679012820994109353671530843675931673966592171746175203513747319135125578249679993510239824630235473958790832808523457317600381 : Int) * 1327780231382420407447443971188910869280693670215767181319577727361238117768918765020185768714959061069416999069086156522519384384793864232745351860865719032872960 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2))))) + ((q11EdgeS005G022082E2LogUp - q11EdgeS005G022082E2LogDown) / q11EdgeS005G022082E2LogDown)) + ((q11EdgeS005G022082E2LogK : Rat) * L2.hi)) = N3.frac (164467965908937694713404890231836758988671607126340679012820994109353671530843675931673966592171746175203513747319135125578249679993510239824630235473958790832808523457317600381) (126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1428087647590 : Int) * 126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000 ≤ (164467965908812001471845299199961366711187141345799066565562239660808089928039372200420874609349908308291095669707736731874638185582657671962096618611490324617417297287566295939 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (164467965908812001471845299199961366711187141345799066565562239660808089928039372200420874609349908308291095669707736731874638185582657671962096618611490324617417297287566295939 : Int) * 1099511627776 < ((1428087647590 : Int)+1) * 126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2))))) + ((q11EdgeS005G022082E2LogK : Rat) * L2.lo))) = N3.frac (1428087647590) 1099511627776 := root129_rdn_cert (1428087647590 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1428087647592 : Int)-1) * 126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000 < (164467965908937694713404890231836758988671607126340679012820994109353671530843675931673966592171746175203513747319135125578249679993510239824630235473958790832808523457317600381 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (164467965908937694713404890231836758988671607126340679012820994109353671530843675931673966592171746175203513747319135125578249679993510239824630235473958790832808523457317600381 : Int) * 1099511627776 ≤ (1428087647592 : Int) * 126626990450136223549599072569743239334172598859383314258535168396114169861690403463381363746162325007383060366543403293849886358718286917948279558264324096000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2))))) + ((q11EdgeS005G022082E2LogUp - q11EdgeS005G022082E2LogDown) / q11EdgeS005G022082E2LogDown)) + ((q11EdgeS005G022082E2LogK : Rat) * L2.hi))) = N3.frac (1428087647592) 1099511627776 := root129_rup_cert (1428087647592 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082E2LogPositive.lo = N3.frac (714043823795) (549755813888) := by simp only [q11EdgeS005G022082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082E2LogPositive.hi = N3.frac (178510955949) (137438953472) := by simp only [q11EdgeS005G022082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1428087647590 : Int) * 549755813888 = (714043823795 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2))))) + ((q11EdgeS005G022082E2LogK : Rat) * L2.lo))) = q11EdgeS005G022082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1428087647592 : Int) * 137438953472 = (178510955949 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082E2LogY * q11EdgeS005G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082E2LogY) * q11EdgeS005G022082E2LogP6) / ((1 : Rat) - (q11EdgeS005G022082E2LogY ^ 2))))) + ((q11EdgeS005G022082E2LogUp - q11EdgeS005G022082E2LogDown) / q11EdgeS005G022082E2LogDown)) + ((q11EdgeS005G022082E2LogK : Rat) * L2.hi))) = q11EdgeS005G022082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082E2LogValue : QI := ⟨((714043823795 : Rat) / 549755813888), ((178510955949 : Rat) / 137438953472)⟩
theorem q11EdgeS005G022082E2LogValue_exact : logI q11EdgeS005G022082E2LogArgument = q11EdgeS005G022082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082E2LogArgument q11EdgeS005G022082E2LogK q11EdgeS005G022082E2LogPositive q11EdgeS005G022082E2LogValue q11EdgeS005G022082E2LogK_exact q11EdgeS005G022082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E2LogArgument = N3.frac (11901784538442675759635259518692481426709361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (11901784538442675759635259518692481426709361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082E2LogPositive.lo = N3.frac (714043823795) (549755813888) := by simp only [q11EdgeS005G022082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082E2LogPositive.hi = N3.frac (178510955949) (137438953472) := by simp only [q11EdgeS005G022082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082E2LogValue.lo = N3.frac (714043823795) (549755813888) := by simp only [q11EdgeS005G022082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082E2LogValue.hi = N3.frac (178510955949) (137438953472) := by simp only [q11EdgeS005G022082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (714043823795 : Int) * 549755813888 = (714043823795 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082E2LogPositive.lo = q11EdgeS005G022082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (178510955949 : Int) * 137438953472 = (178510955949 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082E2LogPositive.hi = q11EdgeS005G022082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082E2AtanMagnitude : Rat := ((3075831164492964380519 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082E2AtanReduced : Rat := ((1562385095287500000000 : Rat) / 3075831164492964380519)
def q11EdgeS005G022082E2AtanRatio : Rat := ((48939026082035619481 : Rat) / 7714047424273428761038)
def q11EdgeS005G022082E2AtanDown : Rat := ((1743864967 : Rat) / 274877906944)
def q11EdgeS005G022082E2AtanUp : Rat := ((6975459869 : Rat) / 1099511627776)
def q11EdgeS005G022082E2AtanIndex : Nat := 2
theorem q11EdgeS005G022082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082E2AtanArgument = q11EdgeS005G022082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082E2AtanArgument = N3.frac (-3075831164492964380519) (1562385095287500000000) := by simp only [q11EdgeS005G022082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3075831164492964380519 : Int) * 1 < (0 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G022082E2AtanArgument) = N3.frac (3075831164492964380519) (1562385095287500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3075831164492964380519) (1562385095287500000000))
  have hBridge8 : q11EdgeS005G022082E2AtanMagnitude = N3.frac (3075831164492964380519) (1562385095287500000000) := by simp only [q11EdgeS005G022082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3075831164492964380519 : Int) * 1562385095287500000000 = (3075831164492964380519 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G022082E2AtanArgument) = q11EdgeS005G022082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G022082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082E2AtanMagnitude = q11EdgeS005G022082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G022082E2AtanMagnitude = N3.frac (3075831164492964380519) (1562385095287500000000) := by simp only [q11EdgeS005G022082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1562385095287500000000 < (3075831164492964380519 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G022082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3075831164492964380519 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3075831164492964380519 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1562385095287500000000 * (3075831164492964380519 : Int) = (1562385095287500000000 : Int) * 1 * (3075831164492964380519 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G022082E2AtanMagnitude) = N3.frac (1562385095287500000000) (3075831164492964380519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G022082E2AtanReduced = N3.frac (1562385095287500000000) (3075831164492964380519) := by simp only [q11EdgeS005G022082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3075831164492964380519 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3075831164492964380519 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1562385095287500000000 : Int) * 3075831164492964380519 = (1562385095287500000000 : Int) * 3075831164492964380519 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G022082E2AtanMagnitude) = q11EdgeS005G022082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G022082E2AtanIndex_exact : atIdx q11EdgeS005G022082E2AtanReduced = q11EdgeS005G022082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G022082E2AtanReduced = N3.frac (1562385095287500000000) (3075831164492964380519) := by simp only [q11EdgeS005G022082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (3075831164492964380519 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 3075831164492964380519 ≤ (1562385095287500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (3075831164492964380519 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 3075831164492964380519 ≤ (1562385095287500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3075831164492964380519 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1562385095287500000000 : Int) * 8 < (5 : Int) * 3075831164492964380519 := by decide +kernel
  have hBridge37 : q11EdgeS005G022082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G022082E2AtanIndex]
theorem q11EdgeS005G022082E2AtanRatio_exact : (q11EdgeS005G022082E2AtanReduced - (q11EdgeS005G022082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082E2AtanReduced * ((q11EdgeS005G022082E2AtanIndex : Rat) / 4)) = q11EdgeS005G022082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G022082E2AtanReduced = N3.frac (1562385095287500000000) (3075831164492964380519) := by simp only [q11EdgeS005G022082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G022082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G022082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G022082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3075831164492964380519 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6151662328985928761038 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1562385095287500000000 : Int) * 2 - (1 : Int) * 3075831164492964380519) * (6151662328985928761038 : Int) = (48939026082035619481 : Int) * 3075831164492964380519 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082E2AtanReduced - ((q11EdgeS005G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (48939026082035619481) (6151662328985928761038) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3075831164492964380519 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3075831164492964380519 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1562385095287500000000 : Int) * (1 : Int) * (3075831164492964380519 : Int) = (781192547643750000000 : Int) * 3075831164492964380519 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082E2AtanReduced * ((q11EdgeS005G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (781192547643750000000) (3075831164492964380519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3075831164492964380519 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3075831164492964380519 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3075831164492964380519 + (781192547643750000000 : Int) * 1) * (3075831164492964380519 : Int) = (3857023712136714380519 : Int) * 1 * 3075831164492964380519 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082E2AtanReduced * ((q11EdgeS005G022082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3857023712136714380519) (3075831164492964380519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6151662328985928761038 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3075831164492964380519 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7714047424273428761038 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3857023712136714380519 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (48939026082035619481 : Int) * 3075831164492964380519 * (7714047424273428761038 : Int) = (48939026082035619481 : Int) * 6151662328985928761038 * (3857023712136714380519 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082E2AtanReduced - ((q11EdgeS005G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082E2AtanReduced * ((q11EdgeS005G022082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (48939026082035619481) (7714047424273428761038) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082E2AtanRatio = N3.frac (48939026082035619481) (7714047424273428761038) := by simp only [q11EdgeS005G022082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (7714047424273428761038 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (7714047424273428761038 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (48939026082035619481 : Int) * 7714047424273428761038 = (48939026082035619481 : Int) * 7714047424273428761038 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082E2AtanReduced - ((q11EdgeS005G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082E2AtanReduced * ((q11EdgeS005G022082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082E2AtanDown_exact : rdn q11EdgeS005G022082E2AtanRatio = q11EdgeS005G022082E2AtanDown := by
  have hBridge1 : q11EdgeS005G022082E2AtanRatio = N3.frac (48939026082035619481) (7714047424273428761038) := by simp only [q11EdgeS005G022082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (7714047424273428761038 : Nat) := by decide +kernel
  have hInt3 : (6975459868 : Int) * 7714047424273428761038 ≤ (48939026082035619481 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (48939026082035619481 : Int) * 1099511627776 < ((6975459868 : Int)+1) * 7714047424273428761038 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082E2AtanRatio) = N3.frac (6975459868) 1099511627776 := root129_rdn_cert (6975459868 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6975459868 : Int) * 274877906944 = (1743864967 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082E2AtanRatio) = q11EdgeS005G022082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082E2AtanUp_exact : rup q11EdgeS005G022082E2AtanRatio = q11EdgeS005G022082E2AtanUp := by
  have hBridge1 : q11EdgeS005G022082E2AtanRatio = N3.frac (48939026082035619481) (7714047424273428761038) := by simp only [q11EdgeS005G022082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (7714047424273428761038 : Nat) := by decide +kernel
  have hInt3 : ((6975459869 : Int)-1) * 7714047424273428761038 < (48939026082035619481 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (48939026082035619481 : Int) * 1099511627776 ≤ (6975459869 : Int) * 7714047424273428761038 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082E2AtanRatio) = N3.frac (6975459869) 1099511627776 := root129_rup_cert (6975459869 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082E2AtanUp = N3.frac (6975459869) (1099511627776) := by simp only [q11EdgeS005G022082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6975459869 : Int) * 1099511627776 = (6975459869 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082E2AtanRatio) = q11EdgeS005G022082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082E2AtanH0 : Rat := ((8532882490527440036846992432148492327808749849323749358363814585001407000240776273573086317173826907989654229182242933 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G022082E2AtanH1 : Rat := ((37643515797484232896703063590855858635306168324107217079489352975128752345488765033652126544763 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G022082E2AtanH2 : Rat := ((298923295015367412954463584022403802891786230923158714751393172121884053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G022082E2AtanH3 : Rat := ((565172394113190785156016931969435336191000785119 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G022082E2AtanH4 : Rat := ((831109131399849388410695 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G022082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082E2AtanP1 : Rat := ((3041065023129911089 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G022082E2AtanP2 : Rat := ((9248076474904126666732356985045165921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G022082E2AtanP3 : Rat := ((28124001899061504570571424795439728725048655401982797969 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G022082E2AtanP4 : Rat := ((85526918485675137789064543205428100077811027308685544152458656330419778241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G022082E2AtanP5 : Rat := ((260092920342869683190318022281902125987079408744450847721644277419420604587483141761426814449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G022082E2AtanP6 : Rat := ((790959482818415115520099643736366409779614710034666504268459384442800678486683366503824026710533252985870524961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G022082E2AtanH6_exact : hsum (-q11EdgeS005G022082E2AtanDown ^ 2) 6 0 = q11EdgeS005G022082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge8 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (-3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082E2AtanH5_exact : hsum (-q11EdgeS005G022082E2AtanDown ^ 2) 5 1 = q11EdgeS005G022082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge8 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (-3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3041065023129911089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH6)) = q11EdgeS005G022082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E2AtanDown ^ 2) 5 0 q11EdgeS005G022082E2AtanH6 q11EdgeS005G022082E2AtanH5 q11EdgeS005G022082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ac11fc7c86f866d1 : q11EdgeS005G022082E2AtanH4 = N3.frac (831109131399849388410695) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanH4_exact : hsum (-q11EdgeS005G022082E2AtanDown ^ 2) 4 2 = q11EdgeS005G022082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge8 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (-3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E2AtanH4 = N3.frac (831109131399849388410695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ac11fc7c86f866d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3041065023129911089 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-3041065023129911089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH5) = N3.frac (-3041065023129911089) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-3041065023129911089 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831109131399849388410695 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH5)) = N3.frac (831109131399849388410695) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831109131399849388410695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831109131399849388410695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH5)) = q11EdgeS005G022082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E2AtanDown ^ 2) 4 1 q11EdgeS005G022082E2AtanH5 q11EdgeS005G022082E2AtanH4 q11EdgeS005G022082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_412310e34921e8be : q11EdgeS005G022082E2AtanH3 = N3.frac (565172394113190785156016931969435336191000785119) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanH3_exact : hsum (-q11EdgeS005G022082E2AtanDown ^ 2) 3 3 = q11EdgeS005G022082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge8 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (-3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E2AtanH3 = N3.frac (565172394113190785156016931969435336191000785119) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_412310e34921e8be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E2AtanH4 = N3.frac (831109131399849388410695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ac11fc7c86f866d1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3041065023129911089 : Int) * (831109131399849388410695 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-2527456909903963294901704652105402366696855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH4) = N3.frac (-2527456909903963294901704652105402366696855) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-2527456909903963294901704652105402366696855 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565172394113190785156016931969435336191000785119 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH4)) = N3.frac (565172394113190785156016931969435336191000785119) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565172394113190785156016931969435336191000785119 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565172394113190785156016931969435336191000785119 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH4)) = q11EdgeS005G022082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E2AtanDown ^ 2) 3 2 q11EdgeS005G022082E2AtanH4 q11EdgeS005G022082E2AtanH3 q11EdgeS005G022082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e64254f811673527 : q11EdgeS005G022082E2AtanH2 = N3.frac (298923295015367412954463584022403802891786230923158714751393172121884053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanH2_exact : hsum (-q11EdgeS005G022082E2AtanDown ^ 2) 2 4 = q11EdgeS005G022082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge8 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (-3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E2AtanH2 = N3.frac (298923295015367412954463584022403802891786230923158714751393172121884053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e64254f811673527
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E2AtanH3 = N3.frac (565172394113190785156016931969435336191000785119) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_412310e34921e8be
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3041065023129911089 : Int) * (565172394113190785156016931969435336191000785119 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-1718725999776217760855852493972403500485286794230583816731664284591 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH3) = N3.frac (-1718725999776217760855852493972403500485286794230583816731664284591) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-1718725999776217760855852493972403500485286794230583816731664284591 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298923295015367412954463584022403802891786230923158714751393172121884053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH3)) = N3.frac (298923295015367412954463584022403802891786230923158714751393172121884053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298923295015367412954463584022403802891786230923158714751393172121884053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298923295015367412954463584022403802891786230923158714751393172121884053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH3)) = q11EdgeS005G022082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E2AtanDown ^ 2) 2 3 q11EdgeS005G022082E2AtanH3 q11EdgeS005G022082E2AtanH2 q11EdgeS005G022082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e850d4835b70e979 : q11EdgeS005G022082E2AtanH1 = N3.frac (37643515797484232896703063590855858635306168324107217079489352975128752345488765033652126544763) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanH1_exact : hsum (-q11EdgeS005G022082E2AtanDown ^ 2) 1 5 = q11EdgeS005G022082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge8 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (-3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E2AtanH1 = N3.frac (37643515797484232896703063590855858635306168324107217079489352975128752345488765033652126544763) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e850d4835b70e979
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E2AtanH2 = N3.frac (298923295015367412954463584022403802891786230923158714751393172121884053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e64254f811673527
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3041065023129911089 : Int) * (298923295015367412954463584022403802891786230923158714751393172121884053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-909045177069977537812730949449780924967590839284832266522528940214074137697296617056963717 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH2) = N3.frac (-909045177069977537812730949449780924967590839284832266522528940214074137697296617056963717) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-909045177069977537812730949449780924967590839284832266522528940214074137697296617056963717 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37643515797484232896703063590855858635306168324107217079489352975128752345488765033652126544763 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH2)) = N3.frac (37643515797484232896703063590855858635306168324107217079489352975128752345488765033652126544763) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37643515797484232896703063590855858635306168324107217079489352975128752345488765033652126544763 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37643515797484232896703063590855858635306168324107217079489352975128752345488765033652126544763 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH2)) = q11EdgeS005G022082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E2AtanDown ^ 2) 1 4 q11EdgeS005G022082E2AtanH2 q11EdgeS005G022082E2AtanH1 q11EdgeS005G022082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b2b04e1c3d287702 : q11EdgeS005G022082E2AtanH0 = N3.frac (8532882490527440036846992432148492327808749849323749358363814585001407000240776273573086317173826907989654229182242933) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanH0_exact : hsum (-q11EdgeS005G022082E2AtanDown ^ 2) 0 6 = q11EdgeS005G022082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge8 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (-3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E2AtanH0 = N3.frac (8532882490527440036846992432148492327808749849323749358363814585001407000240776273573086317173826907989654229182242933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b2b04e1c3d287702
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E2AtanH1 = N3.frac (37643515797484232896703063590855858635306168324107217079489352975128752345488765033652126544763) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e850d4835b70e979
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3041065023129911089 : Int) * (37643515797484232896703063590855858635306168324107217079489352975128752345488765033652126544763 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-114476379239367562187189538859036853831186436423935663737705355557120899088399461315718649687635472531144968576907 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH1) = N3.frac (-114476379239367562187189538859036853831186436423935663737705355557120899088399461315718649687635472531144968576907) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-114476379239367562187189538859036853831186436423935663737705355557120899088399461315718649687635472531144968576907 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532882490527440036846992432148492327808749849323749358363814585001407000240776273573086317173826907989654229182242933 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH1)) = N3.frac (8532882490527440036846992432148492327808749849323749358363814585001407000240776273573086317173826907989654229182242933) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532882490527440036846992432148492327808749849323749358363814585001407000240776273573086317173826907989654229182242933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532882490527440036846992432148492327808749849323749358363814585001407000240776273573086317173826907989654229182242933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082E2AtanDown ^ 2)) * q11EdgeS005G022082E2AtanH1)) = q11EdgeS005G022082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E2AtanDown ^ 2) 0 5 q11EdgeS005G022082E2AtanH1 q11EdgeS005G022082E2AtanH0 q11EdgeS005G022082E2AtanH1_exact hBridge33
theorem q11EdgeS005G022082E2AtanP0_exact : (q11EdgeS005G022082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G022082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_989242116fd197a3 : q11EdgeS005G022082E2AtanP1 = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanP1_exact : (q11EdgeS005G022082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G022082E2AtanP1 = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_989242116fd197a3
  have hBridge2 : q11EdgeS005G022082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge10 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3041065023129911089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E2AtanP0 * (q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3041065023129911089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (3041065023129911089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E2AtanP0 * (q11EdgeS005G022082E2AtanDown ^ 2)) = q11EdgeS005G022082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2AtanDown ^ 2) 0 q11EdgeS005G022082E2AtanP0 q11EdgeS005G022082E2AtanP1 q11EdgeS005G022082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cfd3902cfaf0fbd6 : q11EdgeS005G022082E2AtanP2 = N3.frac (9248076474904126666732356985045165921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanP2_exact : (q11EdgeS005G022082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G022082E2AtanP2 = N3.frac (9248076474904126666732356985045165921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cfd3902cfaf0fbd6
  have hBridge2 : q11EdgeS005G022082E2AtanP1 = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_989242116fd197a3
  have hBridge3 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge10 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3041065023129911089 : Int) * (3041065023129911089 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (9248076474904126666732356985045165921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E2AtanP1 * (q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (9248076474904126666732356985045165921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9248076474904126666732356985045165921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (9248076474904126666732356985045165921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E2AtanP1 * (q11EdgeS005G022082E2AtanDown ^ 2)) = q11EdgeS005G022082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2AtanDown ^ 2) 1 q11EdgeS005G022082E2AtanP1 q11EdgeS005G022082E2AtanP2 q11EdgeS005G022082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba230c4f8cda6194 : q11EdgeS005G022082E2AtanP3 = N3.frac (28124001899061504570571424795439728725048655401982797969) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanP3_exact : (q11EdgeS005G022082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G022082E2AtanP3 = N3.frac (28124001899061504570571424795439728725048655401982797969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ba230c4f8cda6194
  have hBridge2 : q11EdgeS005G022082E2AtanP2 = N3.frac (9248076474904126666732356985045165921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cfd3902cfaf0fbd6
  have hBridge3 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge10 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9248076474904126666732356985045165921 : Int) * (3041065023129911089 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (28124001899061504570571424795439728725048655401982797969 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E2AtanP2 * (q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (28124001899061504570571424795439728725048655401982797969) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28124001899061504570571424795439728725048655401982797969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (28124001899061504570571424795439728725048655401982797969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E2AtanP2 * (q11EdgeS005G022082E2AtanDown ^ 2)) = q11EdgeS005G022082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2AtanDown ^ 2) 2 q11EdgeS005G022082E2AtanP2 q11EdgeS005G022082E2AtanP3 q11EdgeS005G022082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73f1220e87a0ef68 : q11EdgeS005G022082E2AtanP4 = N3.frac (85526918485675137789064543205428100077811027308685544152458656330419778241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanP4_exact : (q11EdgeS005G022082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G022082E2AtanP4 = N3.frac (85526918485675137789064543205428100077811027308685544152458656330419778241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_73f1220e87a0ef68
  have hBridge2 : q11EdgeS005G022082E2AtanP3 = N3.frac (28124001899061504570571424795439728725048655401982797969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ba230c4f8cda6194
  have hBridge3 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge10 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28124001899061504570571424795439728725048655401982797969 : Int) * (3041065023129911089 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (85526918485675137789064543205428100077811027308685544152458656330419778241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E2AtanP3 * (q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (85526918485675137789064543205428100077811027308685544152458656330419778241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85526918485675137789064543205428100077811027308685544152458656330419778241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (85526918485675137789064543205428100077811027308685544152458656330419778241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E2AtanP3 * (q11EdgeS005G022082E2AtanDown ^ 2)) = q11EdgeS005G022082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2AtanDown ^ 2) 3 q11EdgeS005G022082E2AtanP3 q11EdgeS005G022082E2AtanP4 q11EdgeS005G022082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f66f677ffe448973 : q11EdgeS005G022082E2AtanP5 = N3.frac (260092920342869683190318022281902125987079408744450847721644277419420604587483141761426814449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanP5_exact : (q11EdgeS005G022082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G022082E2AtanP5 = N3.frac (260092920342869683190318022281902125987079408744450847721644277419420604587483141761426814449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f66f677ffe448973
  have hBridge2 : q11EdgeS005G022082E2AtanP4 = N3.frac (85526918485675137789064543205428100077811027308685544152458656330419778241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_73f1220e87a0ef68
  have hBridge3 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge10 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85526918485675137789064543205428100077811027308685544152458656330419778241 : Int) * (3041065023129911089 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (260092920342869683190318022281902125987079408744450847721644277419420604587483141761426814449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E2AtanP4 * (q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (260092920342869683190318022281902125987079408744450847721644277419420604587483141761426814449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260092920342869683190318022281902125987079408744450847721644277419420604587483141761426814449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (260092920342869683190318022281902125987079408744450847721644277419420604587483141761426814449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E2AtanP4 * (q11EdgeS005G022082E2AtanDown ^ 2)) = q11EdgeS005G022082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2AtanDown ^ 2) 4 q11EdgeS005G022082E2AtanP4 q11EdgeS005G022082E2AtanP5 q11EdgeS005G022082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f012b5ed3698744 : q11EdgeS005G022082E2AtanP6 = N3.frac (790959482818415115520099643736366409779614710034666504268459384442800678486683366503824026710533252985870524961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanP6_exact : (q11EdgeS005G022082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G022082E2AtanP6 = N3.frac (790959482818415115520099643736366409779614710034666504268459384442800678486683366503824026710533252985870524961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3f012b5ed3698744
  have hBridge2 : q11EdgeS005G022082E2AtanP5 = N3.frac (260092920342869683190318022281902125987079408744450847721644277419420604587483141761426814449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f66f677ffe448973
  have hBridge3 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1743864967 : Int) * (1743864967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3041065023129911089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E2AtanDown ^ 2) = (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanDown) := pow_two q11EdgeS005G022082E2AtanDown
  have hBridge10 : (q11EdgeS005G022082E2AtanDown ^ 2) = N3.frac (3041065023129911089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260092920342869683190318022281902125987079408744450847721644277419420604587483141761426814449 : Int) * (3041065023129911089 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (790959482818415115520099643736366409779614710034666504268459384442800678486683366503824026710533252985870524961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E2AtanP5 * (q11EdgeS005G022082E2AtanDown ^ 2)) = N3.frac (790959482818415115520099643736366409779614710034666504268459384442800678486683366503824026710533252985870524961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (790959482818415115520099643736366409779614710034666504268459384442800678486683366503824026710533252985870524961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (790959482818415115520099643736366409779614710034666504268459384442800678486683366503824026710533252985870524961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E2AtanP5 * (q11EdgeS005G022082E2AtanDown ^ 2)) = q11EdgeS005G022082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E2AtanDown ^ 2) 5 q11EdgeS005G022082E2AtanP5 q11EdgeS005G022082E2AtanP6 q11EdgeS005G022082E2AtanP5_exact hBridge19
def q11EdgeS005G022082E2AtanSeries : QI := ⟨((1124315734144200765857720525017477104246810217733427685133192953935497347711881274290515481505824666826929597871563974393188176006958583847150662202661 : Rat) / (3465 * 2 ^ 494)), ((1124315734305384521357514309800982295696059081653383892410977255877315802379111814145027791543705523905285410258991374459490867095523196991103902403291 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G022082E2AtanShifted : QI := ⟨((7943489800170269473656317211587904514685650842095436465364628993608285548377968089097299460660731077089637492884418304261787928733456995714391186588445175701801343509 : Rat) / (330448150634765625 * 2 ^ 494)), ((1588697960037128230891484870200044973207295263030250679277230750155141544934179535513176743440184024606795694248532822283184724942541929674064086378335274923805204783 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS005G022082E2AtanPositive : QI := ⟨((3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193 : Rat) / (66089630126953125 * 2 ^ 494)), ((18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS005G022082E2AtanValue : QI := ⟨((-1210347522605 : Rat) / 1099511627776), ((-1210347522603 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d54fccdbe1011393 : q11EdgeS005G022082E2AtanSeries.lo = N3.frac (1124315734144200765857720525017477104246810217733427685133192953935497347711881274290515481505824666826929597871563974393188176006958583847150662202661) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d002526f37122173 : q11EdgeS005G022082E2AtanSeries.hi = N3.frac (1124315734305384521357514309800982295696059081653383892410977255877315802379111814145027791543705523905285410258991374459490867095523196991103902403291) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanSeries_exact : atser q11EdgeS005G022082E2AtanRatio = q11EdgeS005G022082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082E2AtanRatio q11EdgeS005G022082E2AtanDown q11EdgeS005G022082E2AtanUp q11EdgeS005G022082E2AtanH0 q11EdgeS005G022082E2AtanP6 q11EdgeS005G022082E2AtanSeries
    q11EdgeS005G022082E2AtanDown_exact q11EdgeS005G022082E2AtanUp_exact q11EdgeS005G022082E2AtanH0_exact q11EdgeS005G022082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E2AtanDown = N3.frac (1743864967) (274877906944) := by simp only [q11EdgeS005G022082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082E2AtanUp = N3.frac (6975459869) (1099511627776) := by simp only [q11EdgeS005G022082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082E2AtanH0 = N3.frac (8532882490527440036846992432148492327808749849323749358363814585001407000240776273573086317173826907989654229182242933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b2b04e1c3d287702
  have hBridge7 : q11EdgeS005G022082E2AtanP6 = N3.frac (790959482818415115520099643736366409779614710034666504268459384442800678486683366503824026710533252985870524961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3f012b5ed3698744
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (1743864967 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G022082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1743864967 : Int) * (8532882490527440036846992432148492327808749849323749358363814585001407000240776273573086317173826907989654229182242933 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (14880194842758512032450659241737880312333958738302215147139384695267597313428450308368913142586487194165090408714302509342028211 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanH0) = N3.frac (14880194842758512032450659241737880312333958738302215147139384695267597313428450308368913142586487194165090408714302509342028211) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1743864967 : Int) * (790959482818415115520099643736366409779614710034666504268459384442800678486683366503824026710533252985870524961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1379326532403472542418759753061030365890236283587318272322122283592184918576757698867639991713371189770607754477386941287 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanP6) = N3.frac (1379326532403472542418759753061030365890236283587318272322122283592184918576757698867639991713371189770607754477386941287) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1379326532403472542418759753061030365890236283587318272322122283592184918576757698867639991713371189770607754477386941287 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (106102040954113272493750750235463874299248944891332174794009406430168070659750592220587691670259322290046750344414380099 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanP6) / (13 : Rat)) = N3.frac (106102040954113272493750750235463874299248944891332174794009406430168070659750592220587691670259322290046750344414380099) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((14880194842758512032450659241737880312333958738302215147139384695267597313428450308368913142586487194165090408714302509342028211 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (106102040954113272493750750235463874299248944891332174794009406430168070659750592220587691670259322290046750344414380099 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (1124315734144200765857720525017477104246810217733427685133192953935497347711881274290515481505824666826929597871563974393188176006958583847150662202661 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanH0) - ((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanP6) / (13 : Rat))) = N3.frac (1124315734144200765857720525017477104246810217733427685133192953935497347711881274290515481505824666826929597871563974393188176006958583847150662202661) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((14880194842758512032450659241737880312333958738302215147139384695267597313428450308368913142586487194165090408714302509342028211 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (106102040954113272493750750235463874299248944891332174794009406430168070659750592220587691670259322290046750344414380099 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (1124315734144200765857720525752764248058815196115120384264957602829292535808813245613000668066889396499001201960236677668085279476982563733942316288731 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanH0) + ((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanP6) / (13 : Rat))) = N3.frac (1124315734144200765857720525752764248058815196115120384264957602829292535808813245613000668066889396499001201960236677668085279476982563733942316288731) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((6975459869 : Int) * 274877906944 - (1743864967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082E2AtanUp - q11EdgeS005G022082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1124315734144200765857720525752764248058815196115120384264957602829292535808813245613000668066889396499001201960236677668085279476982563733942316288731 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (1124315734305384521357514309800982295696059081653383892410977255877315802379111814145027791543705523905285410258991374459490867095523196991103902403291 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanH0) + ((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G022082E2AtanUp - q11EdgeS005G022082E2AtanDown)) = N3.frac (1124315734305384521357514309800982295696059081653383892410977255877315802379111814145027791543705523905285410258991374459490867095523196991103902403291) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G022082E2AtanSeries.lo = N3.frac (1124315734144200765857720525017477104246810217733427685133192953935497347711881274290515481505824666826929597871563974393188176006958583847150662202661) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d54fccdbe1011393
  have hBridge52 : q11EdgeS005G022082E2AtanSeries.hi = N3.frac (1124315734305384521357514309800982295696059081653383892410977255877315802379111814145027791543705523905285410258991374459490867095523196991103902403291) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d002526f37122173
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1124315734144200765857720525017477104246810217733427685133192953935497347711881274290515481505824666826929597871563974393188176006958583847150662202661 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (1124315734144200765857720525017477104246810217733427685133192953935497347711881274290515481505824666826929597871563974393188176006958583847150662202661 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanH0) - ((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanP6) / (13 : Rat))) = q11EdgeS005G022082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1124315734305384521357514309800982295696059081653383892410977255877315802379111814145027791543705523905285410258991374459490867095523196991103902403291 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (1124315734305384521357514309800982295696059081653383892410977255877315802379111814145027791543705523905285410258991374459490867095523196991103902403291 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanH0) + ((q11EdgeS005G022082E2AtanDown * q11EdgeS005G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G022082E2AtanUp - q11EdgeS005G022082E2AtanDown)) = q11EdgeS005G022082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e3811de6d8b7c7cb : q11EdgeS005G022082E2AtanShifted.lo = N3.frac (7943489800170269473656317211587904514685650842095436465364628993608285548377968089097299460660731077089637492884418304261787928733456995714391186588445175701801343509) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e1fd6e531b5d130 : q11EdgeS005G022082E2AtanShifted.hi = N3.frac (1588697960037128230891484870200044973207295263030250679277230750155141544934179535513176743440184024606795694248532822283184724942541929674064086378335274923805204783) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanShifted_exact : atanS q11EdgeS005G022082E2AtanReduced = q11EdgeS005G022082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082E2AtanReduced q11EdgeS005G022082E2AtanRatio q11EdgeS005G022082E2AtanIndex q11EdgeS005G022082E2AtanSeries q11EdgeS005G022082E2AtanShifted
    q11EdgeS005G022082E2AtanIndex_exact q11EdgeS005G022082E2AtanRatio_exact q11EdgeS005G022082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082E2AtanSeries.lo = N3.frac (1124315734144200765857720525017477104246810217733427685133192953935497347711881274290515481505824666826929597871563974393188176006958583847150662202661) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d54fccdbe1011393
  have hBridge9 : q11EdgeS005G022082E2AtanSeries.hi = N3.frac (1124315734305384521357514309800982295696059081653383892410977255877315802379111814145027791543705523905285410258991374459490867095523196991103902403291) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d002526f37122173
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (1124315734144200765857720525017477104246810217733427685133192953935497347711881274290515481505824666826929597871563974393188176006958583847150662202661 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (7943489800170269473656317211587904514685650842095436465364628993608285548377968089097299460660731077089637492884418304261787928733456995714391186588445175701801343509 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G022082E2AtanSeries.lo) = N3.frac (7943489800170269473656317211587904514685650842095436465364628993608285548377968089097299460660731077089637492884418304261787928733456995714391186588445175701801343509) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (1124315734305384521357514309800982295696059081653383892410977255877315802379111814145027791543705523905285410258991374459490867095523196991103902403291 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (1588697960037128230891484870200044973207295263030250679277230750155141544934179535513176743440184024606795694248532822283184724942541929674064086378335274923805204783 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G022082E2AtanSeries.hi) = N3.frac (1588697960037128230891484870200044973207295263030250679277230750155141544934179535513176743440184024606795694248532822283184724942541929674064086378335274923805204783) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082E2AtanShifted.lo = N3.frac (7943489800170269473656317211587904514685650842095436465364628993608285548377968089097299460660731077089637492884418304261787928733456995714391186588445175701801343509) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3811de6d8b7c7cb
  have hBridge21 : q11EdgeS005G022082E2AtanShifted.hi = N3.frac (1588697960037128230891484870200044973207295263030250679277230750155141544934179535513176743440184024606795694248532822283184724942541929674064086378335274923805204783) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e1fd6e531b5d130
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (7943489800170269473656317211587904514685650842095436465364628993608285548377968089097299460660731077089637492884418304261787928733456995714391186588445175701801343509 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (7943489800170269473656317211587904514685650842095436465364628993608285548377968089097299460660731077089637492884418304261787928733456995714391186588445175701801343509 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G022082E2AtanSeries.lo) = q11EdgeS005G022082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (1588697960037128230891484870200044973207295263030250679277230750155141544934179535513176743440184024606795694248532822283184724942541929674064086378335274923805204783 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (1588697960037128230891484870200044973207295263030250679277230750155141544934179535513176743440184024606795694248532822283184724942541929674064086378335274923805204783 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G022082E2AtanSeries.hi) = q11EdgeS005G022082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8bac57f65d3b1053 : q11EdgeS005G022082E2AtanPositive.lo = N3.frac (3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90d9a79ce8ccee2f : q11EdgeS005G022082E2AtanPositive.hi = N3.frac (18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E2AtanPositive_exact : atanP q11EdgeS005G022082E2AtanMagnitude = q11EdgeS005G022082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082E2AtanMagnitude q11EdgeS005G022082E2AtanReduced q11EdgeS005G022082E2AtanShifted q11EdgeS005G022082E2AtanPositive
    q11EdgeS005G022082E2AtanReduced_exact q11EdgeS005G022082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E2AtanMagnitude = N3.frac (3075831164492964380519) (1562385095287500000000) := by simp only [q11EdgeS005G022082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1562385095287500000000 < (3075831164492964380519 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G022082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G022082E2AtanShifted.lo = N3.frac (7943489800170269473656317211587904514685650842095436465364628993608285548377968089097299460660731077089637492884418304261787928733456995714391186588445175701801343509) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3811de6d8b7c7cb
  have hBridge24 : q11EdgeS005G022082E2AtanShifted.hi = N3.frac (1588697960037128230891484870200044973207295263030250679277230750155141544934179535513176743440184024606795694248532822283184724942541929674064086378335274923805204783) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e1fd6e531b5d130
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) - (1588697960037128230891484870200044973207295263030250679277230750155141544934179535513176743440184024606795694248532822283184724942541929674064086378335274923805204783 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082E2AtanShifted.hi) = N3.frac (3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (7943489800170269473656317211587904514685650842095436465364628993608285548377968089097299460660731077089637492884418304261787928733456995714391186588445175701801343509 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082E2AtanShifted.lo) = N3.frac (18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G022082E2AtanPositive.lo = N3.frac (3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8bac57f65d3b1053
  have hBridge46 : q11EdgeS005G022082E2AtanPositive.hi = N3.frac (18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_90d9a79ce8ccee2f
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082E2AtanShifted.hi) = q11EdgeS005G022082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082E2AtanShifted.lo) = q11EdgeS005G022082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G022082E2AtanValue_exact : atanI q11EdgeS005G022082E2AtanArgument = q11EdgeS005G022082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082E2AtanArgument q11EdgeS005G022082E2AtanMagnitude q11EdgeS005G022082E2AtanPositive q11EdgeS005G022082E2AtanValue
    q11EdgeS005G022082E2AtanMagnitude_exact q11EdgeS005G022082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E2AtanArgument = N3.frac (-3075831164492964380519) (1562385095287500000000) := by simp only [q11EdgeS005G022082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3075831164492964380519 : Int) * 1 < (0 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082E2AtanPositive.lo = N3.frac (3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8bac57f65d3b1053
  have hBridge10 : q11EdgeS005G022082E2AtanPositive.hi = N3.frac (18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_90d9a79ce8ccee2f
  have hBridge11 : (-q11EdgeS005G022082E2AtanPositive.hi) = N3.frac (-18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651) (((330448150634765625 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : (-1210347522605 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (-18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3810920369195364945148659658798739662847872268700192041232368537605420828419993701663277342888769873919663588416095689040460079187213857411007183181062043853677133824 rfl
  have hInt14 : (-18605075755434904703365265978550320068945650174527260649343223387349022268212101583650632479538831640023760266603879202663973840638074411828031075519845991672645084651 : Int) * 1099511627776 < ((-1210347522605 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13090421391499811745065769093128324789369147363071878330216035939116318351283893601019317418228417126187836905858394855229426226638932874755079472818937956146322866175 rfl
  have hBridge15 : (rdn (-q11EdgeS005G022082E2AtanPositive.hi)) = N3.frac (-1210347522605) 1099511627776 := root129_rdn_cert (-1210347522605 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G022082E2AtanPositive.lo) = N3.frac (-3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193) (((66089630126953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((-1210347522603 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (-3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 762184096138939153530348469967604953816773806659504610624946036429482334110961214820079000007074394072807868800850227707532910292855138874129698171120853797654495231 rfl
  have hInt19 : (-3721015151083906604495930426066904766828750511542361679212122706404547948012385994559687905420024631513201262888009492101860128437489861290150479737496811818917994193 : Int) * 1099511627776 ≤ (-1210347522603 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2618084256000096184512537280417807936626630119694909463664734858914865501829816245716439952216363005948692230054047881146444350872374207559087633028879146202345504768 rfl
  have hBridge20 : (rup (-q11EdgeS005G022082E2AtanPositive.lo)) = N3.frac (-1210347522603) 1099511627776 := root129_rup_cert (-1210347522603 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G022082E2AtanValue.lo = N3.frac (-1210347522605) (1099511627776) := by simp only [q11EdgeS005G022082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G022082E2AtanValue.hi = N3.frac (-1210347522603) (1099511627776) := by simp only [q11EdgeS005G022082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1210347522605 : Int) * 1099511627776 = (-1210347522605 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G022082E2AtanPositive.hi)) = q11EdgeS005G022082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1210347522603 : Int) * 1099511627776 = (-1210347522603 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G022082E2AtanPositive.lo)) = q11EdgeS005G022082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G022082E2 : EV := ⟨⟨((-391440252875 : Rat) / 1099511627776), ((-195720126435 : Rat) / 549755813888)⟩, ⟨((714043823795 : Rat) / 1099511627776), ((178510955949 : Rat) / 274877906944)⟩, ⟨((-1210347522605 : Rat) / 1099511627776), ((-1210347522603 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G022082E2AtU_exact : edge q11EdgeS005G022082E2U q11EdgeS005G022082Y = q11EdgeS005G022082E2 := by
  refine q11Edge082_exact q11EdgeS005G022082E2U q11EdgeS005G022082Y q11EdgeS005G022082E2LogArgument q11EdgeS005G022082E2AtanArgument q11EdgeS005G022082E2LogValue q11EdgeS005G022082E2AtanValue q11EdgeS005G022082E2
    q11EdgeS005G022082E2LogArgument_exact q11EdgeS005G022082E2AtanArgument_exact q11EdgeS005G022082E2LogValue_exact q11EdgeS005G022082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E2U = N3.frac (-3075831164492964380519) (1802050350894318845000) := by simp only [q11EdgeS005G022082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1802050350894318845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3075831164492964380519 : Int) * 1 < (0 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G022082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082E2LogValue.lo = N3.frac (714043823795) (549755813888) := by simp only [q11EdgeS005G022082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082E2LogValue.hi = N3.frac (178510955949) (137438953472) := by simp only [q11EdgeS005G022082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (714043823795 : Int) * (1099511627776 : Int) = (714043823795 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.lo) = N3.frac (714043823795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (178510955949 : Int) * (274877906944 : Int) = (178510955949 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.hi) = N3.frac (178510955949) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082E2AtanValue.lo = N3.frac (-1210347522605) (1099511627776) := by simp only [q11EdgeS005G022082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082E2AtanValue.hi = N3.frac (-1210347522603) (1099511627776) := by simp only [q11EdgeS005G022082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((178510955949 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-96366950995 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.hi) - (1 : Rat)) = N3.frac (-96366950995) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (99068765732306224530835111936000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3075831164492964380519 : Int) * (-96366950995 : Int) * (99068765732306224530835111936000 : Int) = (59281694219517456495951001133281 : Int) * 1802050350894318845000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.hi) - (1 : Rat))) = N3.frac (59281694219517456495951001133281) (99068765732306224530835111936000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (-1210347522605 : Int) * (12383595716538278066354388992 : Int) = (-11818930808976265532649609375 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082E2AtanValue.lo) = N3.frac (-11818930808976265532649609375) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (99068765732306224530835111936000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (99068765732306224530835111936000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((59281694219517456495951001133281 : Int) * 12383595716538278066354388992 + (-11818930808976265532649609375 : Int) * 99068765732306224530835111936000) * (99068765732306224530835111936000 : Int) = (-35269752252292667765245873866719 : Int) * 99068765732306224530835111936000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E2AtanValue.lo)) = N3.frac (-35269752252292667765245873866719) (99068765732306224530835111936000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((714043823795 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-385467803981 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.lo) - (1 : Rat)) = N3.frac (-385467803981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3075831164492964380519 : Int) * (-385467803981 : Int) * (1981375314646124490616702238720000 : Int) = (1185633884393424961083512987046139 : Int) * 1802050350894318845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.lo) - (1 : Rat))) = N3.frac (1185633884393424961083512987046139) (1981375314646124490616702238720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (-1210347522603 : Int) * (12383595716538278066354388992 : Int) = (-11818930808956735718958515625 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082E2AtanValue.hi) = N3.frac (-11818930808956735718958515625) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1185633884393424961083512987046139 : Int) * 12383595716538278066354388992 + (-11818930808956735718958515625 : Int) * 1981375314646124490616702238720000) * (1981375314646124490616702238720000 : Int) = (-705395045039652753949849512953861 : Int) * 1981375314646124490616702238720000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E2AtanValue.hi)) = N3.frac (-705395045039652753949849512953861) (1981375314646124490616702238720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (99068765732306224530835111936000 : Nat) := by decide +kernel
  have hInt79 : (-391440252875 : Int) * 99068765732306224530835111936000 ≤ (-35269752252292667765245873866719 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-35269752252292667765245873866719 : Int) * 1099511627776 < ((-391440252875 : Int)+1) * 99068765732306224530835111936000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E2AtanValue.lo))) = N3.frac (-391440252875) 1099511627776 := root129_rdn_cert (-391440252875 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1981375314646124490616702238720000 : Nat) := by decide +kernel
  have hInt83 : ((-391440252870 : Int)-1) * 1981375314646124490616702238720000 < (-705395045039652753949849512953861 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-705395045039652753949849512953861 : Int) * 1099511627776 ≤ (-391440252870 : Int) * 1981375314646124490616702238720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E2AtanValue.hi))) = N3.frac (-391440252870) 1099511627776 := root129_rup_cert (-391440252870 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082E2.g.lo = N3.frac (-391440252875) (1099511627776) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-391440252875 : Int) * 1099511627776 = (-391440252875 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E2AtanValue.lo))) = q11EdgeS005G022082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082E2.g.hi = N3.frac (-195720126435) (549755813888) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-391440252870 : Int) * 549755813888 = (-195720126435 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E2AtanValue.hi))) = q11EdgeS005G022082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082E2.l.lo = N3.frac (714043823795) (1099511627776) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (714043823795 : Int) * 1099511627776 = (714043823795 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.lo) = q11EdgeS005G022082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082E2.l.hi = N3.frac (178510955949) (274877906944) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (178510955949 : Int) * 274877906944 = (178510955949 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E2LogValue.hi) = q11EdgeS005G022082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082E2.a.lo = N3.frac (-1210347522605) (1099511627776) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1210347522605 : Int) * 1099511627776 = (-1210347522605 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082E2AtanValue.lo = q11EdgeS005G022082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082E2.a.hi = N3.frac (-1210347522603) (1099511627776) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1210347522603 : Int) * 1099511627776 = (-1210347522603 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082E2AtanValue.hi = q11EdgeS005G022082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082E2_exact : edge (q11EdgeS005G022082X - 2) q11EdgeS005G022082Y = q11EdgeS005G022082E2 := by
  rw [q11EdgeS005G022082E2U_exact]
  exact q11EdgeS005G022082E2AtU_exact

end Li2Lean.P0.Q11Data
end
