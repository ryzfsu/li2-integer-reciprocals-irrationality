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

def q11EdgeS005G022082P06U : Rat := ((-1273780813598645535519 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082P06LogArgument : Rat := ((4063564747068557817930457121090830290599361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082P06AtanArgument : Rat := ((-424593604532881845173 : Rat) / 520795031762500000000)
theorem q11EdgeS005G022082P06U_exact : q11EdgeS005G022082X - pinnedEdge 6 = q11EdgeS005G022082P06U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 32 - (32 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (-1273780813598645535519 : Int) * 1802050350894318845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X - pinnedEdge 6) = N3.frac (-1273780813598645535519) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082P06U = N3.frac (-1273780813598645535519) (1802050350894318845000) := by simp only [q11EdgeS005G022082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1273780813598645535519 : Int) * 1802050350894318845000 = (-1273780813598645535519 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X - pinnedEdge 6) = q11EdgeS005G022082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082P06LogArgument_exact : q11EdgeS005G022082P06U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082P06LogArgument := by
  have hBridge1 : q11EdgeS005G022082P06U = N3.frac (-1273780813598645535519) (1802050350894318845000) := by simp only [q11EdgeS005G022082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1273780813598645535519 : Int) * (-1273780813598645535519 : Int) * (3247385467158337676087497696522134025000000 : Int) = (1622517561092027363222800871090830290599361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P06U * q11EdgeS005G022082P06U) = N3.frac (1622517561092027363222800871090830290599361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06U ^ 2) = (q11EdgeS005G022082P06U * q11EdgeS005G022082P06U) := pow_two q11EdgeS005G022082P06U
  have hBridge8 : (q11EdgeS005G022082P06U ^ 2) = N3.frac (1622517561092027363222800871090830290599361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1622517561092027363222800871090830290599361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (4063564747068557817930457121090830290599361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082P06U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (4063564747068557817930457121090830290599361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082P06LogArgument = N3.frac (4063564747068557817930457121090830290599361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4063564747068557817930457121090830290599361 : Int) * 3247385467158337676087497696522134025000000 = (4063564747068557817930457121090830290599361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082P06U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082P06AtanArgument_exact : q11EdgeS005G022082P06U / q11EdgeS005G022082Y = q11EdgeS005G022082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G022082P06U = N3.frac (-1273780813598645535519) (1802050350894318845000) := by simp only [q11EdgeS005G022082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1273780813598645535519 : Int) * 360410070178863769 * (520795031762500000000 : Int) = (-424593604532881845173 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P06U / q11EdgeS005G022082Y) = N3.frac (-424593604532881845173) (520795031762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082P06AtanArgument = N3.frac (-424593604532881845173) (520795031762500000000) := by simp only [q11EdgeS005G022082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-424593604532881845173 : Int) * 520795031762500000000 = (-424593604532881845173 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P06U / q11EdgeS005G022082Y) = q11EdgeS005G022082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082P06LogK : Int := 0
def q11EdgeS005G022082P06LogDown : Rat := ((1375856588263 : Rat) / 1099511627776)
def q11EdgeS005G022082P06LogUp : Rat := ((171982073533 : Rat) / 137438953472)
def q11EdgeS005G022082P06LogY : Rat := ((276344960487 : Rat) / 2475368216039)
theorem q11EdgeS005G022082P06LogK_exact : logRed q11EdgeS005G022082P06LogArgument = q11EdgeS005G022082P06LogK := by
  have hBridge1 : q11EdgeS005G022082P06LogArgument = N3.frac (4063564747068557817930457121090830290599361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (403916010825554656848700929393013354514241 : Int) * 4063564747068557817930457121090830290599361 + (-505433949546974625798078873924230750476436 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082P06LogArgument.num = (4063564747068557817930457121090830290599361 : Int) ∧ q11EdgeS005G022082P06LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (403916010825554656848700929393013354514241) (-505433949546974625798078873924230750476436) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4063564747068557817930457121090830290599361 := by decide +kernel
  have hInt6 : (4063564747068557817930457121090830290599361 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4063564747068557817930457121090830290599361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3247385467158337676087497696522134025000000 := by decide +kernel
  have hInt9 : (3247385467158337676087497696522134025000000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3247385467158337676087497696522134025000000 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4063564747068557817930457121090830290599361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (4063564747068557817930457121090830290599361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P06LogArgument / pow2z (0 : Int)) = N3.frac (4063564747068557817930457121090830290599361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (4063564747068557817930457121090830290599361 : Int) * 3 ≤ (4 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G022082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3247385467158337676087497696522134025000000 ≤ (4063564747068557817930457121090830290599361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G022082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 141 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4063564747068557817930457121090830290599361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G022082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G022082P06LogDown_exact : rdn (q11EdgeS005G022082P06LogArgument / pow2z q11EdgeS005G022082P06LogK) = q11EdgeS005G022082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P06LogArgument = N3.frac (4063564747068557817930457121090830290599361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4063564747068557817930457121090830290599361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (4063564747068557817930457121090830290599361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P06LogArgument / pow2z q11EdgeS005G022082P06LogK) = N3.frac (4063564747068557817930457121090830290599361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3247385467158337676087497696522134025000000 : Nat) := by decide +kernel
  have hInt17 : (1375856588263 : Int) * 3247385467158337676087497696522134025000000 ≤ (4063564747068557817930457121090830290599361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4063564747068557817930457121090830290599361 : Int) * 1099511627776 < ((1375856588263 : Int)+1) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082P06LogArgument / pow2z q11EdgeS005G022082P06LogK)) = N3.frac (1375856588263) 1099511627776 := root129_rdn_cert (1375856588263 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P06LogDown = N3.frac (1375856588263) (1099511627776) := by simp only [q11EdgeS005G022082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1375856588263 : Int) * 1099511627776 = (1375856588263 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082P06LogArgument / pow2z q11EdgeS005G022082P06LogK)) = q11EdgeS005G022082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P06LogUp_exact : rup (q11EdgeS005G022082P06LogArgument / pow2z q11EdgeS005G022082P06LogK) = q11EdgeS005G022082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P06LogArgument = N3.frac (4063564747068557817930457121090830290599361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4063564747068557817930457121090830290599361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (4063564747068557817930457121090830290599361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P06LogArgument / pow2z q11EdgeS005G022082P06LogK) = N3.frac (4063564747068557817930457121090830290599361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3247385467158337676087497696522134025000000 : Nat) := by decide +kernel
  have hInt17 : ((1375856588264 : Int)-1) * 3247385467158337676087497696522134025000000 < (4063564747068557817930457121090830290599361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4063564747068557817930457121090830290599361 : Int) * 1099511627776 ≤ (1375856588264 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082P06LogArgument / pow2z q11EdgeS005G022082P06LogK)) = N3.frac (1375856588264) 1099511627776 := root129_rup_cert (1375856588264 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P06LogUp = N3.frac (171982073533) (137438953472) := by simp only [q11EdgeS005G022082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1375856588264 : Int) * 137438953472 = (171982073533 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082P06LogArgument / pow2z q11EdgeS005G022082P06LogK)) = q11EdgeS005G022082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P06LogY_exact : logCoordinate q11EdgeS005G022082P06LogDown = q11EdgeS005G022082P06LogY := by
  have hBridge1 : q11EdgeS005G022082P06LogDown = N3.frac (1375856588263) (1099511627776) := by simp only [q11EdgeS005G022082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1375856588263 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (276344960487 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082P06LogDown - (1 : Rat)) = N3.frac (276344960487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1375856588263 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2475368216039 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P06LogDown + (1 : Rat)) = N3.frac (2475368216039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (276344960487 : Int) * 1099511627776 * (2475368216039 : Int) = (276344960487 : Int) * 1099511627776 * (2475368216039 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082P06LogDown - (1 : Rat)) / (q11EdgeS005G022082P06LogDown + (1 : Rat))) = N3.frac (276344960487) (2475368216039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082P06LogDown = ((q11EdgeS005G022082P06LogDown - (1 : Rat)) / (q11EdgeS005G022082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082P06LogDown = N3.frac (276344960487) (2475368216039) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (276344960487 : Int) * 2475368216039 = (276344960487 : Int) * 2475368216039 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082P06LogDown = q11EdgeS005G022082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082P06LogH0 : Rat := ((3339433955615443354346588147235385864177760306767065971253775583680087395196198052105395511997731305363512459619087121971673932 : Rat) / 3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385)
def q11EdgeS005G022082P06LogH1 : Rat := ((546819104273745169474663088670852696865337349813837979502129068233804264037684282957214772004316923489 : Rat) / 1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555)
def q11EdgeS005G022082P06LogH2 : Rat := ((17873769868306761427061204768425240554442102394791477287866985590845085221472 : Rat) / 88572640324910226878605265691712814596700751638462222012531768368191369387985)
def q11EdgeS005G022082P06LogH3 : Rat := ((417046023536964108784435586939045603394979379941975 : Rat) / 2891012478408396102766291569182229993031867800566957)
def q11EdgeS005G022082P06LogH4 : Rat := ((68089224689416169466839252 : Rat) / 606617332692634036308102579)
def q11EdgeS005G022082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P06LogP1 : Rat := ((76366537186561591277169 : Rat) / 6127447804976101376849521)
def q11EdgeS005G022082P06LogP2 : Rat := ((5831848001866494360898834727375460308580654561 : Rat) / 37545616602706442893068721677691298610803477929441)
def q11EdgeS005G022082P06LogP3 : Rat := ((445358037300912553986663851856152174848442226094912081990557995017809 : Rat) / 230058806038727862022351339458994323627794160099901875357225372384912647761)
def q11EdgeS005G022082P06LogP4 : Rat := ((34010451116874222814722096213617396398595718684392876743495379162954960038966489295210102721 : Rat) / 1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481)
def q11EdgeS005G022082P06LogP5 : Rat := ((2597260379948510541345143786030736761718272721785087530319718088544715077056252199950839789856215491367278072076849 : Rat) / 8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601)
def q11EdgeS005G022082P06LogP6 : Rat := ((198343781388521017794862639629806365130768640582993723189217594993577531048040997010029345105810063991327958503528909994759719666227160481 : Rat) / 52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121)
theorem q11EdgeS005G022082P06LogH6_exact : hsum (q11EdgeS005G022082P06LogY ^ 2) 6 0 = q11EdgeS005G022082P06LogH6 := by
  have hBridge1 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge8 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082P06LogH5_exact : hsum (q11EdgeS005G022082P06LogY ^ 2) 5 1 = q11EdgeS005G022082P06LogH5 := by
  have hBridge1 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge8 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76366537186561591277169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6127447804976101376849521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH6)) = q11EdgeS005G022082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 5 0 q11EdgeS005G022082P06LogH6 q11EdgeS005G022082P06LogH5 q11EdgeS005G022082P06LogH6_exact hBridge32
theorem q11EdgeS005G022082P06LogH4_exact : hsum (q11EdgeS005G022082P06LogY ^ 2) 4 2 = q11EdgeS005G022082P06LogH4 := by
  have hBridge1 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge8 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P06LogH4 = N3.frac (68089224689416169466839252) (606617332692634036308102579) := by simp only [q11EdgeS005G022082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67401925854737115145344731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76366537186561591277169 : Int) * (1 : Int) * (67401925854737115145344731 : Int) = (76366537186561591277169 : Int) * 6127447804976101376849521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH5) = N3.frac (76366537186561591277169) (67401925854737115145344731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67401925854737115145344731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (606617332692634036308102579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67401925854737115145344731 + (76366537186561591277169 : Int) * 9) * (606617332692634036308102579 : Int) = (68089224689416169466839252 : Int) * 9 * 67401925854737115145344731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH5)) = N3.frac (68089224689416169466839252) (606617332692634036308102579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (606617332692634036308102579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (606617332692634036308102579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68089224689416169466839252 : Int) * 606617332692634036308102579 = (68089224689416169466839252 : Int) * 606617332692634036308102579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH5)) = q11EdgeS005G022082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 4 1 q11EdgeS005G022082P06LogH5 q11EdgeS005G022082P06LogH4 q11EdgeS005G022082P06LogH5_exact hBridge32
theorem q11EdgeS005G022082P06LogH3_exact : hsum (q11EdgeS005G022082P06LogY ^ 2) 3 3 = q11EdgeS005G022082P06LogH3 := by
  have hBridge1 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge8 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P06LogH3 = N3.frac (417046023536964108784435586939045603394979379941975) (2891012478408396102766291569182229993031867800566957) := by simp only [q11EdgeS005G022082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P06LogH4 = N3.frac (68089224689416169466839252) (606617332692634036308102579) := by simp only [q11EdgeS005G022082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (606617332692634036308102579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (413001782629770871823755938454604284718838257223851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76366537186561591277169 : Int) * (68089224689416169466839252 : Int) * (413001782629770871823755938454604284718838257223851 : Int) = (577748701027605280097092640634474096591588959732 : Int) * 6127447804976101376849521 * 606617332692634036308102579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH4) = N3.frac (577748701027605280097092640634474096591588959732) (413001782629770871823755938454604284718838257223851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (413001782629770871823755938454604284718838257223851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2891012478408396102766291569182229993031867800566957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 413001782629770871823755938454604284718838257223851 + (577748701027605280097092640634474096591588959732 : Int) * 7) * (2891012478408396102766291569182229993031867800566957 : Int) = (417046023536964108784435586939045603394979379941975 : Int) * 7 * 413001782629770871823755938454604284718838257223851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH4)) = N3.frac (417046023536964108784435586939045603394979379941975) (2891012478408396102766291569182229993031867800566957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2891012478408396102766291569182229993031867800566957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2891012478408396102766291569182229993031867800566957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (417046023536964108784435586939045603394979379941975 : Int) * 2891012478408396102766291569182229993031867800566957 = (417046023536964108784435586939045603394979379941975 : Int) * 2891012478408396102766291569182229993031867800566957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH4)) = q11EdgeS005G022082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 3 2 q11EdgeS005G022082P06LogH4 q11EdgeS005G022082P06LogH3 q11EdgeS005G022082P06LogH4_exact hBridge32
theorem q11EdgeS005G022082P06LogH2_exact : hsum (q11EdgeS005G022082P06LogY ^ 2) 2 4 = q11EdgeS005G022082P06LogH2 := by
  have hBridge1 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge8 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P06LogH2 = N3.frac (17873769868306761427061204768425240554442102394791477287866985590845085221472) (88572640324910226878605265691712814596700751638462222012531768368191369387985) := by simp only [q11EdgeS005G022082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P06LogH3 = N3.frac (417046023536964108784435586939045603394979379941975) (2891012478408396102766291569182229993031867800566957) := by simp only [q11EdgeS005G022082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2891012478408396102766291569182229993031867800566957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17714528064982045375721053138342562919340150327692444402506353673638273877597 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76366537186561591277169 : Int) * (417046023536964108784435586939045603394979379941975 : Int) * (17714528064982045375721053138342562919340150327692444402506353673638273877597 : Int) = (31848360664943210268030326016535527020390413419806577072126383441362268775 : Int) * 6127447804976101376849521 * 2891012478408396102766291569182229993031867800566957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH3) = N3.frac (31848360664943210268030326016535527020390413419806577072126383441362268775) (17714528064982045375721053138342562919340150327692444402506353673638273877597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17714528064982045375721053138342562919340150327692444402506353673638273877597 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (88572640324910226878605265691712814596700751638462222012531768368191369387985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17714528064982045375721053138342562919340150327692444402506353673638273877597 + (31848360664943210268030326016535527020390413419806577072126383441362268775 : Int) * 5) * (88572640324910226878605265691712814596700751638462222012531768368191369387985 : Int) = (17873769868306761427061204768425240554442102394791477287866985590845085221472 : Int) * 5 * 17714528064982045375721053138342562919340150327692444402506353673638273877597 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH3)) = N3.frac (17873769868306761427061204768425240554442102394791477287866985590845085221472) (88572640324910226878605265691712814596700751638462222012531768368191369387985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88572640324910226878605265691712814596700751638462222012531768368191369387985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88572640324910226878605265691712814596700751638462222012531768368191369387985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17873769868306761427061204768425240554442102394791477287866985590845085221472 : Int) * 88572640324910226878605265691712814596700751638462222012531768368191369387985 = (17873769868306761427061204768425240554442102394791477287866985590845085221472 : Int) * 88572640324910226878605265691712814596700751638462222012531768368191369387985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH3)) = q11EdgeS005G022082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 2 3 q11EdgeS005G022082P06LogH3 q11EdgeS005G022082P06LogH2 q11EdgeS005G022082P06LogH3_exact hBridge32
theorem q11EdgeS005G022082P06LogH1_exact : hsum (q11EdgeS005G022082P06LogY ^ 2) 1 5 = q11EdgeS005G022082P06LogH1 := by
  have hBridge1 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge8 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P06LogH1 = N3.frac (546819104273745169474663088670852696865337349813837979502129068233804264037684282957214772004316923489) (1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555) := by simp only [q11EdgeS005G022082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P06LogH2 = N3.frac (17873769868306761427061204768425240554442102394791477287866985590845085221472) (88572640324910226878605265691712814596700751638462222012531768368191369387985) := by simp only [q11EdgeS005G022082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (88572640324910226878605265691712814596700751638462222012531768368191369387985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (542724230539808892356793887359659072449879260312606794911189293231018683462374382921790736681210405185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76366537186561591277169 : Int) * (17873769868306761427061204768425240554442102394791477287866985590845085221472 : Int) * (542724230539808892356793887359659072449879260312606794911189293231018683462374382921790736681210405185 : Int) = (1364957911312092372623067103731208138486029833743728196979925000928526858436633345141345107702172768 : Int) * 6127447804976101376849521 * 88572640324910226878605265691712814596700751638462222012531768368191369387985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH2) = N3.frac (1364957911312092372623067103731208138486029833743728196979925000928526858436633345141345107702172768) (542724230539808892356793887359659072449879260312606794911189293231018683462374382921790736681210405185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (542724230539808892356793887359659072449879260312606794911189293231018683462374382921790736681210405185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 542724230539808892356793887359659072449879260312606794911189293231018683462374382921790736681210405185 + (1364957911312092372623067103731208138486029833743728196979925000928526858436633345141345107702172768 : Int) * 3) * (1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555 : Int) = (546819104273745169474663088670852696865337349813837979502129068233804264037684282957214772004316923489 : Int) * 3 * 542724230539808892356793887359659072449879260312606794911189293231018683462374382921790736681210405185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH2)) = N3.frac (546819104273745169474663088670852696865337349813837979502129068233804264037684282957214772004316923489) (1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (546819104273745169474663088670852696865337349813837979502129068233804264037684282957214772004316923489 : Int) * 1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555 = (546819104273745169474663088670852696865337349813837979502129068233804264037684282957214772004316923489 : Int) * 1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH2)) = q11EdgeS005G022082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 1 4 q11EdgeS005G022082P06LogH2 q11EdgeS005G022082P06LogH1 q11EdgeS005G022082P06LogH2_exact hBridge32
theorem q11EdgeS005G022082P06LogH0_exact : hsum (q11EdgeS005G022082P06LogY ^ 2) 0 6 = q11EdgeS005G022082P06LogH0 := by
  have hBridge1 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge8 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P06LogH0 = N3.frac (3339433955615443354346588147235385864177760306767065971253775583680087395196198052105395511997731305363512459619087121971673932) (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385) := by simp only [q11EdgeS005G022082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P06LogH1 = N3.frac (546819104273745169474663088670852696865337349813837979502129068233804264037684282957214772004316923489) (1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555) := by simp only [q11EdgeS005G022082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76366537186561591277169 : Int) * (546819104273745169474663088670852696865337349813837979502129068233804264037684282957214772004316923489 : Int) * (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 : Int) = (13919560486947753615774743993908136062082605606563340348038812083582194592687760461173456382155773438048257616332542788507547 : Int) * 6127447804976101376849521 * 1628172691619426677070381662078977217349637780937820384733567879693056050387123148765372210043631215555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH1) = N3.frac (13919560486947753615774743993908136062082605606563340348038812083582194592687760461173456382155773438048257616332542788507547) (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 + (13919560486947753615774743993908136062082605606563340348038812083582194592687760461173456382155773438048257616332542788507547 : Int) * 1) * (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 : Int) = (3339433955615443354346588147235385864177760306767065971253775583680087395196198052105395511997731305363512459619087121971673932 : Int) * 1 * 3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH1)) = N3.frac (3339433955615443354346588147235385864177760306767065971253775583680087395196198052105395511997731305363512459619087121971673932) (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3339433955615443354346588147235385864177760306767065971253775583680087395196198052105395511997731305363512459619087121971673932 : Int) * 3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 = (3339433955615443354346588147235385864177760306767065971253775583680087395196198052105395511997731305363512459619087121971673932 : Int) * 3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P06LogY ^ 2) * q11EdgeS005G022082P06LogH1)) = q11EdgeS005G022082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 0 5 q11EdgeS005G022082P06LogH1 q11EdgeS005G022082P06LogH0 q11EdgeS005G022082P06LogH1_exact hBridge32
theorem q11EdgeS005G022082P06LogP0_exact : (q11EdgeS005G022082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P06LogP0 := by
  have hBridge1 : q11EdgeS005G022082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082P06LogP1_exact : (q11EdgeS005G022082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P06LogP1 := by
  have hBridge1 : q11EdgeS005G022082P06LogP1 = N3.frac (76366537186561591277169) (6127447804976101376849521) := by simp only [q11EdgeS005G022082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge10 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (76366537186561591277169 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 1 * 6127447804976101376849521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P06LogP0 * (q11EdgeS005G022082P06LogY ^ 2)) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76366537186561591277169 : Int) * 6127447804976101376849521 = (76366537186561591277169 : Int) * 6127447804976101376849521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P06LogP0 * (q11EdgeS005G022082P06LogY ^ 2)) = q11EdgeS005G022082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 0 q11EdgeS005G022082P06LogP0 q11EdgeS005G022082P06LogP1 q11EdgeS005G022082P06LogP0_exact hBridge19
theorem q11EdgeS005G022082P06LogP2_exact : (q11EdgeS005G022082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P06LogP2 := by
  have hBridge1 : q11EdgeS005G022082P06LogP2 = N3.frac (5831848001866494360898834727375460308580654561) (37545616602706442893068721677691298610803477929441) := by simp only [q11EdgeS005G022082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P06LogP1 = N3.frac (76366537186561591277169) (6127447804976101376849521) := by simp only [q11EdgeS005G022082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge10 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge9.trans hBridge8
  have hInt11 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37545616602706442893068721677691298610803477929441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76366537186561591277169 : Int) * (76366537186561591277169 : Int) * (37545616602706442893068721677691298610803477929441 : Int) = (5831848001866494360898834727375460308580654561 : Int) * 6127447804976101376849521 * 6127447804976101376849521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P06LogP1 * (q11EdgeS005G022082P06LogY ^ 2)) = N3.frac (5831848001866494360898834727375460308580654561) (37545616602706442893068721677691298610803477929441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37545616602706442893068721677691298610803477929441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37545616602706442893068721677691298610803477929441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5831848001866494360898834727375460308580654561 : Int) * 37545616602706442893068721677691298610803477929441 = (5831848001866494360898834727375460308580654561 : Int) * 37545616602706442893068721677691298610803477929441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P06LogP1 * (q11EdgeS005G022082P06LogY ^ 2)) = q11EdgeS005G022082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 1 q11EdgeS005G022082P06LogP1 q11EdgeS005G022082P06LogP2 q11EdgeS005G022082P06LogP1_exact hBridge19
theorem q11EdgeS005G022082P06LogP3_exact : (q11EdgeS005G022082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P06LogP3 := by
  have hBridge1 : q11EdgeS005G022082P06LogP3 = N3.frac (445358037300912553986663851856152174848442226094912081990557995017809) (230058806038727862022351339458994323627794160099901875357225372384912647761) := by simp only [q11EdgeS005G022082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P06LogP2 = N3.frac (5831848001866494360898834727375460308580654561) (37545616602706442893068721677691298610803477929441) := by simp only [q11EdgeS005G022082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge10 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge9.trans hBridge8
  have hInt11 : (37545616602706442893068721677691298610803477929441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (230058806038727862022351339458994323627794160099901875357225372384912647761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5831848001866494360898834727375460308580654561 : Int) * (76366537186561591277169 : Int) * (230058806038727862022351339458994323627794160099901875357225372384912647761 : Int) = (445358037300912553986663851856152174848442226094912081990557995017809 : Int) * 37545616602706442893068721677691298610803477929441 * 6127447804976101376849521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P06LogP2 * (q11EdgeS005G022082P06LogY ^ 2)) = N3.frac (445358037300912553986663851856152174848442226094912081990557995017809) (230058806038727862022351339458994323627794160099901875357225372384912647761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230058806038727862022351339458994323627794160099901875357225372384912647761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (230058806038727862022351339458994323627794160099901875357225372384912647761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (445358037300912553986663851856152174848442226094912081990557995017809 : Int) * 230058806038727862022351339458994323627794160099901875357225372384912647761 = (445358037300912553986663851856152174848442226094912081990557995017809 : Int) * 230058806038727862022351339458994323627794160099901875357225372384912647761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P06LogP2 * (q11EdgeS005G022082P06LogY ^ 2)) = q11EdgeS005G022082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 2 q11EdgeS005G022082P06LogP2 q11EdgeS005G022082P06LogP3 q11EdgeS005G022082P06LogP2_exact hBridge19
theorem q11EdgeS005G022082P06LogP4_exact : (q11EdgeS005G022082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P06LogP4 := by
  have hBridge1 : q11EdgeS005G022082P06LogP4 = N3.frac (34010451116874222814722096213617396398595718684392876743495379162954960038966489295210102721) (1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481) := by simp only [q11EdgeS005G022082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P06LogP3 = N3.frac (445358037300912553986663851856152174848442226094912081990557995017809) (230058806038727862022351339458994323627794160099901875357225372384912647761) := by simp only [q11EdgeS005G022082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge10 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge9.trans hBridge8
  have hInt11 : (230058806038727862022351339458994323627794160099901875357225372384912647761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (445358037300912553986663851856152174848442226094912081990557995017809 : Int) * (76366537186561591277169 : Int) * (1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481 : Int) = (34010451116874222814722096213617396398595718684392876743495379162954960038966489295210102721 : Int) * 230058806038727862022351339458994323627794160099901875357225372384912647761 * 6127447804976101376849521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P06LogP3 * (q11EdgeS005G022082P06LogY ^ 2)) = N3.frac (34010451116874222814722096213617396398595718684392876743495379162954960038966489295210102721) (1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34010451116874222814722096213617396398595718684392876743495379162954960038966489295210102721 : Int) * 1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481 = (34010451116874222814722096213617396398595718684392876743495379162954960038966489295210102721 : Int) * 1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P06LogP3 * (q11EdgeS005G022082P06LogY ^ 2)) = q11EdgeS005G022082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 3 q11EdgeS005G022082P06LogP3 q11EdgeS005G022082P06LogP4 q11EdgeS005G022082P06LogP3_exact hBridge19
theorem q11EdgeS005G022082P06LogP5_exact : (q11EdgeS005G022082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P06LogP5 := by
  have hBridge1 : q11EdgeS005G022082P06LogP5 = N3.frac (2597260379948510541345143786030736761718272721785087530319718088544715077056252199950839789856215491367278072076849) (8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601) := by simp only [q11EdgeS005G022082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P06LogP4 = N3.frac (34010451116874222814722096213617396398595718684392876743495379162954960038966489295210102721) (1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481) := by simp only [q11EdgeS005G022082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge10 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge9.trans hBridge8
  have hInt11 : (1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34010451116874222814722096213617396398595718684392876743495379162954960038966489295210102721 : Int) * (76366537186561591277169 : Int) * (8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601 : Int) = (2597260379948510541345143786030736761718272721785087530319718088544715077056252199950839789856215491367278072076849 : Int) * 1409673326077425694433230876258854733636050026785991675093998164236412164837336059537118796574572481 * 6127447804976101376849521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P06LogP4 * (q11EdgeS005G022082P06LogY ^ 2)) = N3.frac (2597260379948510541345143786030736761718272721785087530319718088544715077056252199950839789856215491367278072076849) (8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2597260379948510541345143786030736761718272721785087530319718088544715077056252199950839789856215491367278072076849 : Int) * 8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601 = (2597260379948510541345143786030736761718272721785087530319718088544715077056252199950839789856215491367278072076849 : Int) * 8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P06LogP4 * (q11EdgeS005G022082P06LogY ^ 2)) = q11EdgeS005G022082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 4 q11EdgeS005G022082P06LogP4 q11EdgeS005G022082P06LogP5 q11EdgeS005G022082P06LogP4_exact hBridge19
theorem q11EdgeS005G022082P06LogP6_exact : (q11EdgeS005G022082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P06LogP6 := by
  have hBridge1 : q11EdgeS005G022082P06LogP6 = N3.frac (198343781388521017794862639629806365130768640582993723189217594993577531048040997010029345105810063991327958503528909994759719666227160481) (52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121) := by simp only [q11EdgeS005G022082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P06LogP5 = N3.frac (2597260379948510541345143786030736761718272721785087530319718088544715077056252199950839789856215491367278072076849) (8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601) := by simp only [q11EdgeS005G022082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge10 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge9.trans hBridge8
  have hInt11 : (8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2597260379948510541345143786030736761718272721785087530319718088544715077056252199950839789856215491367278072076849 : Int) * (76366537186561591277169 : Int) * (52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121 : Int) = (198343781388521017794862639629806365130768640582993723189217594993577531048040997010029345105810063991327958503528909994759719666227160481 : Int) * 8637699727606482079820294553873968124975786236780526314040874731419494027541585173101875469131365017988218706500661244631601 * 6127447804976101376849521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P06LogP5 * (q11EdgeS005G022082P06LogY ^ 2)) = N3.frac (198343781388521017794862639629806365130768640582993723189217594993577531048040997010029345105810063991327958503528909994759719666227160481) (52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (198343781388521017794862639629806365130768640582993723189217594993577531048040997010029345105810063991327958503528909994759719666227160481 : Int) * 52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121 = (198343781388521017794862639629806365130768640582993723189217594993577531048040997010029345105810063991327958503528909994759719666227160481 : Int) * 52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P06LogP5 * (q11EdgeS005G022082P06LogY ^ 2)) = q11EdgeS005G022082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06LogY ^ 2) 5 q11EdgeS005G022082P06LogP5 q11EdgeS005G022082P06LogP6 q11EdgeS005G022082P06LogP5_exact hBridge19
def q11EdgeS005G022082P06LogPositive : QI := ⟨((246521946225 : Rat) / 1099511627776), ((246521946229 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082P06LogPositive_exact : logPos q11EdgeS005G022082P06LogArgument q11EdgeS005G022082P06LogK = q11EdgeS005G022082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082P06LogArgument q11EdgeS005G022082P06LogK q11EdgeS005G022082P06LogDown q11EdgeS005G022082P06LogUp q11EdgeS005G022082P06LogY q11EdgeS005G022082P06LogH0 q11EdgeS005G022082P06LogP6 q11EdgeS005G022082P06LogPositive
    q11EdgeS005G022082P06LogDown_exact q11EdgeS005G022082P06LogUp_exact q11EdgeS005G022082P06LogY_exact q11EdgeS005G022082P06LogH0_exact q11EdgeS005G022082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P06LogDown = N3.frac (1375856588263) (1099511627776) := by simp only [q11EdgeS005G022082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P06LogUp = N3.frac (171982073533) (137438953472) := by simp only [q11EdgeS005G022082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P06LogY = N3.frac (276344960487) (2475368216039) := by simp only [q11EdgeS005G022082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082P06LogH0 = N3.frac (3339433955615443354346588147235385864177760306767065971253775583680087395196198052105395511997731305363512459619087121971673932) (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385) := by simp only [q11EdgeS005G022082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P06LogP6 = N3.frac (198343781388521017794862639629806365130768640582993723189217594993577531048040997010029345105810063991327958503528909994759719666227160481) (52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121) := by simp only [q11EdgeS005G022082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1375856588263 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2475368216039 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2475368216039 ≤ (276344960487 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G022082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (276344960487 : Int) * (3339433955615443354346588147235385864177760306767065971253775583680087395196198052105395511997731305363512459619087121971673932 : Int) * (8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015 : Int) = (922835744513495805523894641251025244924401520717701844539046891521639113274200104321691889922520192014322781824968813792272782271787924884 : Int) * 2475368216039 * 3325514395128495600730813403241477728115677701160502630905736771596505200603510291644222055615575531925464202002754579183166385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0) = N3.frac (922835744513495805523894641251025244924401520717701844539046891521639113274200104321691889922520192014322781824968813792272782271787924884) (8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (922835744513495805523894641251025244924401520717701844539046891521639113274200104321691889922520192014322781824968813792272782271787924884 : Int) * (8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015 : Int) = (1845671489026991611047789282502050489848803041435403689078093783043278226548400208643383779845040384028645563649937627584545564543575849768 : Int) * 1 * 8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0)) = N3.frac (1845671489026991611047789282502050489848803041435403689078093783043278226548400208643383779845040384028645563649937627584545564543575849768) (8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (131013947824280098504261738860223827607205356063278673625727966937189940163060721520352811003850948380605403794269272214540102129406247273483574127128861836347719 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (276344960487 : Int) * (198343781388521017794862639629806365130768640582993723189217594993577531048040997010029345105810063991327958503528909994759719666227160481 : Int) * (131013947824280098504261738860223827607205356063278673625727966937189940163060721520352811003850948380605403794269272214540102129406247273483574127128861836347719 : Int) = (54811304430653006657890340020091360279523354569846105078893351912945351836241905017492644515975568967810466203316072282564054108222741491488152914247 : Int) * 2475368216039 * 52927054235965007393089636233696123289841581796804832180834860684071003922263318083819389882067546178432780480247708640616415466014130590383658313121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) = N3.frac (54811304430653006657890340020091360279523354569846105078893351912945351836241905017492644515975568967810466203316072282564054108222741491488152914247) (131013947824280098504261738860223827607205356063278673625727966937189940163060721520352811003850948380605403794269272214540102129406247273483574127128861836347719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2475368216039 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (276344960487 : Int) * (276344960487 : Int) * (6127447804976101376849521 : Int) = (76366537186561591277169 : Int) * 2475368216039 * 2475368216039 := by decide +kernel
  have hBridge36 : (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) = N3.frac (76366537186561591277169) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G022082P06LogY ^ 2) = (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogY) := pow_two q11EdgeS005G022082P06LogY
  have hBridge38 : (q11EdgeS005G022082P06LogY ^ 2) = N3.frac (76366537186561591277169) (6127447804976101376849521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6127447804976101376849521 - (76366537186561591277169 : Int) * 1) * (6127447804976101376849521 : Int) = (6051081267789539785572352 : Int) * 1 * 6127447804976101376849521 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2)) = N3.frac (6051081267789539785572352) (6127447804976101376849521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (131013947824280098504261738860223827607205356063278673625727966937189940163060721520352811003850948380605403794269272214540102129406247273483574127128861836347719 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6127447804976101376849521 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (129381117674285838599045868944342421301406796035536764827006754291001153441292150314100500745340012105145636286067594392751434673044835722692746518794213447958528 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6051081267789539785572352 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (54811304430653006657890340020091360279523354569846105078893351912945351836241905017492644515975568967810466203316072282564054108222741491488152914247 : Int) * 6127447804976101376849521 * (129381117674285838599045868944342421301406796035536764827006754291001153441292150314100500745340012105145636286067594392751434673044835722692746518794213447958528 : Int) = (54811304430653006657890340020091360279523354569846105078893351912945351836241905017492644515975568967810466203316072282564054108222741491488152914247 : Int) * 131013947824280098504261738860223827607205356063278673625727966937189940163060721520352811003850948380605403794269272214540102129406247273483574127128861836347719 * (6051081267789539785572352 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2))) = N3.frac (54811304430653006657890340020091360279523354569846105078893351912945351836241905017492644515975568967810466203316072282564054108222741491488152914247) (129381117674285838599045868944342421301406796035536764827006754291001153441292150314100500745340012105145636286067594392751434673044835722692746518794213447958528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (129381117674285838599045868944342421301406796035536764827006754291001153441292150314100500745340012105145636286067594392751434673044835722692746518794213447958528 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (64690558837142919299522934472171210650703398017768382413503377145500576720646075157050250372670006052572818143033797196375717336522417861346373259397106723979264 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (54811304430653006657890340020091360279523354569846105078893351912945351836241905017492644515975568967810466203316072282564054108222741491488152914247 : Int) * (64690558837142919299522934472171210650703398017768382413503377145500576720646075157050250372670006052572818143033797196375717336522417861346373259397106723979264 : Int) = (54811304430653006657890340020091360279523354569846105078893351912945351836241905017492644515975568967810466203316072282564054108222741491488152914247 : Int) * 1 * 129381117674285838599045868944342421301406796035536764827006754291001153441292150314100500745340012105145636286067594392751434673044835722692746518794213447958528 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2)))) = N3.frac (54811304430653006657890340020091360279523354569846105078893351912945351836241905017492644515975568967810466203316072282564054108222741491488152914247) (64690558837142919299522934472171210650703398017768382413503377145500576720646075157050250372670006052572818143033797196375717336522417861346373259397106723979264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G022082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G022082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G022082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G022082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((171982073533 : Int) * 1099511627776 - (1375856588263 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G022082P06LogUp - q11EdgeS005G022082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1375856588263 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1375856588263 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1375856588263 : Int) = (1 : Int) * 1099511627776 * (1375856588263 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G022082P06LogUp - q11EdgeS005G022082P06LogDown) / q11EdgeS005G022082P06LogDown) = N3.frac (1) (1375856588263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (64690558837142919299522934472171210650703398017768382413503377145500576720646075157050250372670006052572818143033797196375717336522417861346373259397106723979264 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1845671489026991611047789282502050489848803041435403689078093783043278226548400208643383779845040384028645563649937627584545564543575849768 : Int) * 64690558837142919299522934472171210650703398017768382413503377145500576720646075157050250372670006052572818143033797196375717336522417861346373259397106723979264 - (54811304430653006657890340020091360279523354569846105078893351912945351836241905017492644515975568967810466203316072282564054108222741491488152914247 : Int) * 8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015) * (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) = (5584154086851125681124599868928002461897596448110072654176280564083078215944045160011778189598094510902860242381871235531825832026339091718563953811108933451222073 : Int) * 8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015 * 64690558837142919299522934472171210650703398017768382413503377145500576720646075157050250372670006052572818143033797196375717336522417861346373259397106723979264 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2))))) = N3.frac (5584154086851125681124599868928002461897596448110072654176280564083078215944045160011778189598094510902860242381871235531825832026339091718563953811108933451222073) (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G022082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((5584154086851125681124599868928002461897596448110072654176280564083078215944045160011778189598094510902860242381871235531825832026339091718563953811108933451222073 : Int) * 1 + (0 : Int) * 24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640) * (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) = (5584154086851125681124599868928002461897596448110072654176280564083078215944045160011778189598094510902860242381871235531825832026339091718563953811108933451222073 : Int) * 24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2))))) + ((q11EdgeS005G022082P06LogK : Rat) * L2.lo)) = N3.frac (5584154086851125681124599868928002461897596448110072654176280564083078215944045160011778189598094510902860242381871235531825832026339091718563953811108933451222073) (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (64690558837142919299522934472171210650703398017768382413503377145500576720646075157050250372670006052572818143033797196375717336522417861346373259397106723979264 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1845671489026991611047789282502050489848803041435403689078093783043278226548400208643383779845040384028645563649937627584545564543575849768 : Int) * 64690558837142919299522934472171210650703398017768382413503377145500576720646075157050250372670006052572818143033797196375717336522417861346373259397106723979264 + (54811304430653006657890340020091360279523354569846105078893351912945351836241905017492644515975568967810466203316072282564054108222741491488152914247 : Int) * 8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015) * (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) = (5584154086893330385536202684054578023713066795525305637195062064993826096917013080925684456461563847180161430487085294508379207683913413381895464759554811195192263 : Int) * 8231872635681238307354893198639247063775855784149165957473699699077764284344897096788534557891104646444594812428515333636572740256762649015 * 64690558837142919299522934472171210650703398017768382413503377145500576720646075157050250372670006052572818143033797196375717336522417861346373259397106723979264 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2))))) = N3.frac (5584154086893330385536202684054578023713066795525305637195062064993826096917013080925684456461563847180161430487085294508379207683913413381895464759554811195192263) (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1375856588263 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((5584154086893330385536202684054578023713066795525305637195062064993826096917013080925684456461563847180161430487085294508379207683913413381895464759554811195192263 : Int) * 1375856588263 + (1 : Int) * 24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640) * (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) = (5584154086911432464898807863554544314940575735219888076551136613716015443214697068874258243502942203687762384438211401334799292264164861020386548648375932021273543 : Int) * 24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 * 1375856588263 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2))))) + ((q11EdgeS005G022082P06LogUp - q11EdgeS005G022082P06LogDown) / q11EdgeS005G022082P06LogDown)) = N3.frac (5584154086911432464898807863554544314940575735219888076551136613716015443214697068874258243502942203687762384438211401334799292264164861020386548648375932021273543) (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G022082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((5584154086911432464898807863554544314940575735219888076551136613716015443214697068874258243502942203687762384438211401334799292264164861020386548648375932021273543 : Int) * 1 + (0 : Int) * 24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640) * (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Int) = (5584154086911432464898807863554544314940575735219888076551136613716015443214697068874258243502942203687762384438211401334799292264164861020386548648375932021273543 : Int) * 24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2))))) + ((q11EdgeS005G022082P06LogUp - q11EdgeS005G022082P06LogDown) / q11EdgeS005G022082P06LogDown)) + ((q11EdgeS005G022082P06LogK : Rat) * L2.hi)) = N3.frac (5584154086911432464898807863554544314940575735219888076551136613716015443214697068874258243502942203687762384438211401334799292264164861020386548648375932021273543) (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Nat) := by decide +kernel
  have hInt113 : (246521946225 : Int) * 24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 ≤ (5584154086851125681124599868928002461897596448110072654176280564083078215944045160011778189598094510902860242381871235531825832026339091718563953811108933451222073 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (5584154086851125681124599868928002461897596448110072654176280564083078215944045160011778189598094510902860242381871235531825832026339091718563953811108933451222073 : Int) * 1099511627776 < ((246521946225 : Int)+1) * 24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2))))) + ((q11EdgeS005G022082P06LogK : Rat) * L2.lo))) = N3.frac (246521946225) 1099511627776 := root129_rdn_cert (246521946225 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 : Nat) := by decide +kernel
  have hInt117 : ((246521946229 : Int)-1) * 24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 < (5584154086911432464898807863554544314940575735219888076551136613716015443214697068874258243502942203687762384438211401334799292264164861020386548648375932021273543 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (5584154086911432464898807863554544314940575735219888076551136613716015443214697068874258243502942203687762384438211401334799292264164861020386548648375932021273543 : Int) * 1099511627776 ≤ (246521946229 : Int) * 24905865152300023930316329771785916100520808236840827229198800201017722037448738935464346393477952330240534985068011920604651174561130876618353704867886088732016640 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2))))) + ((q11EdgeS005G022082P06LogUp - q11EdgeS005G022082P06LogDown) / q11EdgeS005G022082P06LogDown)) + ((q11EdgeS005G022082P06LogK : Rat) * L2.hi))) = N3.frac (246521946229) 1099511627776 := root129_rup_cert (246521946229 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G022082P06LogPositive.lo = N3.frac (246521946225) (1099511627776) := by simp only [q11EdgeS005G022082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G022082P06LogPositive.hi = N3.frac (246521946229) (1099511627776) := by simp only [q11EdgeS005G022082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (246521946225 : Int) * 1099511627776 = (246521946225 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2))))) + ((q11EdgeS005G022082P06LogK : Rat) * L2.lo))) = q11EdgeS005G022082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (246521946229 : Int) * 1099511627776 = (246521946229 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082P06LogY * q11EdgeS005G022082P06LogP6) / ((1 : Rat) - (q11EdgeS005G022082P06LogY ^ 2))))) + ((q11EdgeS005G022082P06LogUp - q11EdgeS005G022082P06LogDown) / q11EdgeS005G022082P06LogDown)) + ((q11EdgeS005G022082P06LogK : Rat) * L2.hi))) = q11EdgeS005G022082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G022082P06LogValue : QI := ⟨((246521946225 : Rat) / 1099511627776), ((246521946229 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082P06LogValue_exact : logI q11EdgeS005G022082P06LogArgument = q11EdgeS005G022082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082P06LogArgument q11EdgeS005G022082P06LogK q11EdgeS005G022082P06LogPositive q11EdgeS005G022082P06LogValue q11EdgeS005G022082P06LogK_exact q11EdgeS005G022082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P06LogArgument = N3.frac (4063564747068557817930457121090830290599361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (4063564747068557817930457121090830290599361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P06LogPositive.lo = N3.frac (246521946225) (1099511627776) := by simp only [q11EdgeS005G022082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082P06LogPositive.hi = N3.frac (246521946229) (1099511627776) := by simp only [q11EdgeS005G022082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082P06LogValue.lo = N3.frac (246521946225) (1099511627776) := by simp only [q11EdgeS005G022082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082P06LogValue.hi = N3.frac (246521946229) (1099511627776) := by simp only [q11EdgeS005G022082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (246521946225 : Int) * 1099511627776 = (246521946225 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P06LogPositive.lo = q11EdgeS005G022082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (246521946229 : Int) * 1099511627776 = (246521946229 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082P06LogPositive.hi = q11EdgeS005G022082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082P06AtanMagnitude : Rat := ((424593604532881845173 : Rat) / 520795031762500000000)
def q11EdgeS005G022082P06AtanReduced : Rat := ((424593604532881845173 : Rat) / 520795031762500000000)
def q11EdgeS005G022082P06AtanRatio : Rat := ((135989322844027380692 : Rat) / 3356960940648645535519)
def q11EdgeS005G022082P06AtanDown : Rat := ((44540834511 : Rat) / 1099511627776)
def q11EdgeS005G022082P06AtanUp : Rat := ((2783802157 : Rat) / 68719476736)
def q11EdgeS005G022082P06AtanIndex : Nat := 3
theorem q11EdgeS005G022082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082P06AtanArgument = q11EdgeS005G022082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082P06AtanArgument = N3.frac (-424593604532881845173) (520795031762500000000) := by simp only [q11EdgeS005G022082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-424593604532881845173 : Int) * 1 < (0 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G022082P06AtanArgument) = N3.frac (424593604532881845173) (520795031762500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-424593604532881845173) (520795031762500000000))
  have hBridge8 : q11EdgeS005G022082P06AtanMagnitude = N3.frac (424593604532881845173) (520795031762500000000) := by simp only [q11EdgeS005G022082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (424593604532881845173 : Int) * 520795031762500000000 = (424593604532881845173 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G022082P06AtanArgument) = q11EdgeS005G022082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G022082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082P06AtanMagnitude = q11EdgeS005G022082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G022082P06AtanMagnitude = N3.frac (424593604532881845173) (520795031762500000000) := by simp only [q11EdgeS005G022082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (424593604532881845173 : Int) * 1 ≤ (1 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082P06AtanReduced = N3.frac (424593604532881845173) (520795031762500000000) := by simp only [q11EdgeS005G022082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (424593604532881845173 : Int) * 520795031762500000000 = (424593604532881845173 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P06AtanMagnitude = q11EdgeS005G022082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082P06AtanIndex_exact : atIdx q11EdgeS005G022082P06AtanReduced = q11EdgeS005G022082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G022082P06AtanReduced = N3.frac (424593604532881845173) (520795031762500000000) := by simp only [q11EdgeS005G022082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 520795031762500000000 ≤ (424593604532881845173 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 520795031762500000000 ≤ (424593604532881845173 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 520795031762500000000 ≤ (424593604532881845173 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G022082P06AtanIndex]
theorem q11EdgeS005G022082P06AtanRatio_exact : (q11EdgeS005G022082P06AtanReduced - (q11EdgeS005G022082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082P06AtanReduced * ((q11EdgeS005G022082P06AtanIndex : Rat) / 4)) = q11EdgeS005G022082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G022082P06AtanReduced = N3.frac (424593604532881845173) (520795031762500000000) := by simp only [q11EdgeS005G022082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G022082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G022082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G022082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((424593604532881845173 : Int) * 4 - (3 : Int) * 520795031762500000000) * (520795031762500000000 : Int) = (33997330711006845173 : Int) * 520795031762500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082P06AtanReduced - ((q11EdgeS005G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (33997330711006845173) (520795031762500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2083180127050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (424593604532881845173 : Int) * (3 : Int) * (2083180127050000000000 : Int) = (1273780813598645535519 : Int) * 520795031762500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P06AtanReduced * ((q11EdgeS005G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1273780813598645535519) (2083180127050000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2083180127050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2083180127050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2083180127050000000000 + (1273780813598645535519 : Int) * 1) * (2083180127050000000000 : Int) = (3356960940648645535519 : Int) * 1 * 2083180127050000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082P06AtanReduced * ((q11EdgeS005G022082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3356960940648645535519) (2083180127050000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2083180127050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3356960940648645535519 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3356960940648645535519 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (33997330711006845173 : Int) * 2083180127050000000000 * (3356960940648645535519 : Int) = (135989322844027380692 : Int) * 520795031762500000000 * (3356960940648645535519 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082P06AtanReduced - ((q11EdgeS005G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P06AtanReduced * ((q11EdgeS005G022082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (135989322844027380692) (3356960940648645535519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082P06AtanRatio = N3.frac (135989322844027380692) (3356960940648645535519) := by simp only [q11EdgeS005G022082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3356960940648645535519 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3356960940648645535519 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (135989322844027380692 : Int) * 3356960940648645535519 = (135989322844027380692 : Int) * 3356960940648645535519 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082P06AtanReduced - ((q11EdgeS005G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P06AtanReduced * ((q11EdgeS005G022082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082P06AtanDown_exact : rdn q11EdgeS005G022082P06AtanRatio = q11EdgeS005G022082P06AtanDown := by
  have hBridge1 : q11EdgeS005G022082P06AtanRatio = N3.frac (135989322844027380692) (3356960940648645535519) := by simp only [q11EdgeS005G022082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3356960940648645535519 : Nat) := by decide +kernel
  have hInt3 : (44540834511 : Int) * 3356960940648645535519 ≤ (135989322844027380692 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (135989322844027380692 : Int) * 1099511627776 < ((44540834511 : Int)+1) * 3356960940648645535519 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082P06AtanRatio) = N3.frac (44540834511) 1099511627776 := root129_rdn_cert (44540834511 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (44540834511 : Int) * 1099511627776 = (44540834511 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082P06AtanRatio) = q11EdgeS005G022082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082P06AtanUp_exact : rup q11EdgeS005G022082P06AtanRatio = q11EdgeS005G022082P06AtanUp := by
  have hBridge1 : q11EdgeS005G022082P06AtanRatio = N3.frac (135989322844027380692) (3356960940648645535519) := by simp only [q11EdgeS005G022082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3356960940648645535519 : Nat) := by decide +kernel
  have hInt3 : ((44540834512 : Int)-1) * 3356960940648645535519 < (135989322844027380692 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (135989322844027380692 : Int) * 1099511627776 ≤ (44540834512 : Int) * 3356960940648645535519 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082P06AtanRatio) = N3.frac (44540834512) 1099511627776 := root129_rup_cert (44540834512 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P06AtanUp = N3.frac (2783802157) (68719476736) := by simp only [q11EdgeS005G022082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (44540834512 : Int) * 68719476736 = (2783802157 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082P06AtanRatio) = q11EdgeS005G022082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082P06AtanH0 : Rat := ((993622918378803375591434014515692763992781521543337455304845907419239251222543891399920198761181424953666865749165754644797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G022082P06AtanH1 : Rat := ((821546250205887533414613384821673701774578173803744284136683372627424038230471787024631451116216809 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G022082P06AtanH2 : Rat := ((135887957365211061792516960547306168975451136705240670912990383349431966077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G022082P06AtanH3 : Rat := ((16056026165488775531052498123309358846778059320135 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G022082P06AtanH4 : Rat := ((13280329042310494324285847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G022082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P06AtanP1 : Rat := ((1983885938936288609121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G022082P06AtanP2 : Rat := ((3935803418709119455966097240565736724392641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G022082P06AtanP3 : Rat := ((7808185060794396109730188765004105642832671847432514355377878561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G022082P06AtanP4 : Rat := ((15490548550722392281626182425907643430452662957272196560186110334148195042250334954881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G022082P06AtanP5 : Rat := ((30731481456188057946315110076534424756003200119087142489820178524374259162064413479179474308179899780069601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G022082P06AtanP6 : Rat := ((60967753943612787272065826270924275147098258213930973416681682529143758852773542259265895481661976040267086163301278516863430721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G022082P06AtanH6_exact : hsum (-q11EdgeS005G022082P06AtanDown ^ 2) 6 0 = q11EdgeS005G022082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge8 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (-1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082P06AtanH5_exact : hsum (-q11EdgeS005G022082P06AtanDown ^ 2) 5 1 = q11EdgeS005G022082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge8 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (-1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1983885938936288609121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH6)) = q11EdgeS005G022082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P06AtanDown ^ 2) 5 0 q11EdgeS005G022082P06AtanH6 q11EdgeS005G022082P06AtanH5 q11EdgeS005G022082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_220f8259a2f7da1d : q11EdgeS005G022082P06AtanH4 = N3.frac (13280329042310494324285847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanH4_exact : hsum (-q11EdgeS005G022082P06AtanDown ^ 2) 4 2 = q11EdgeS005G022082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge8 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (-1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P06AtanH4 = N3.frac (13280329042310494324285847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_220f8259a2f7da1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1983885938936288609121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1983885938936288609121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH5) = N3.frac (-1983885938936288609121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1983885938936288609121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280329042310494324285847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH5)) = N3.frac (13280329042310494324285847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280329042310494324285847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280329042310494324285847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH5)) = q11EdgeS005G022082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P06AtanDown ^ 2) 4 1 q11EdgeS005G022082P06AtanH5 q11EdgeS005G022082P06AtanH4 q11EdgeS005G022082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_06a942a3c7edba51 : q11EdgeS005G022082P06AtanH3 = N3.frac (16056026165488775531052498123309358846778059320135) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanH3_exact : hsum (-q11EdgeS005G022082P06AtanDown ^ 2) 3 3 = q11EdgeS005G022082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge8 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (-1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P06AtanH3 = N3.frac (16056026165488775531052498123309358846778059320135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06a942a3c7edba51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P06AtanH4 = N3.frac (13280329042310494324285847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_220f8259a2f7da1d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1983885938936288609121 : Int) * (13280329042310494324285847 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2927406450165224169719290938536338491028378943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH4) = N3.frac (-2927406450165224169719290938536338491028378943) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2927406450165224169719290938536338491028378943 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16056026165488775531052498123309358846778059320135 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH4)) = N3.frac (16056026165488775531052498123309358846778059320135) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16056026165488775531052498123309358846778059320135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16056026165488775531052498123309358846778059320135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH4)) = q11EdgeS005G022082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P06AtanDown ^ 2) 3 2 q11EdgeS005G022082P06AtanH4 q11EdgeS005G022082P06AtanH3 q11EdgeS005G022082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c234c3b351704e04 : q11EdgeS005G022082P06AtanH2 = N3.frac (135887957365211061792516960547306168975451136705240670912990383349431966077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanH2_exact : hsum (-q11EdgeS005G022082P06AtanDown ^ 2) 2 4 = q11EdgeS005G022082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge8 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (-1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P06AtanH2 = N3.frac (135887957365211061792516960547306168975451136705240670912990383349431966077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c234c3b351704e04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P06AtanH3 = N3.frac (16056026165488775531052498123309358846778059320135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06a942a3c7edba51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1983885938936288609121 : Int) * (16056026165488775531052498123309358846778059320135 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-31853324544906317079389401979711348653024670836397772474658830019951335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH3) = N3.frac (-31853324544906317079389401979711348653024670836397772474658830019951335) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-31853324544906317079389401979711348653024670836397772474658830019951335 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135887957365211061792516960547306168975451136705240670912990383349431966077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH3)) = N3.frac (135887957365211061792516960547306168975451136705240670912990383349431966077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135887957365211061792516960547306168975451136705240670912990383349431966077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135887957365211061792516960547306168975451136705240670912990383349431966077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH3)) = q11EdgeS005G022082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P06AtanDown ^ 2) 2 3 q11EdgeS005G022082P06AtanH3 q11EdgeS005G022082P06AtanH2 q11EdgeS005G022082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_734d72180fbb0927 : q11EdgeS005G022082P06AtanH1 = N3.frac (821546250205887533414613384821673701774578173803744284136683372627424038230471787024631451116216809) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanH1_exact : hsum (-q11EdgeS005G022082P06AtanDown ^ 2) 1 5 = q11EdgeS005G022082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge8 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (-1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P06AtanH1 = N3.frac (821546250205887533414613384821673701774578173803744284136683372627424038230471787024631451116216809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_734d72180fbb0927
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P06AtanH2 = N3.frac (135887957365211061792516960547306168975451136705240670912990383349431966077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c234c3b351704e04
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1983885938936288609121 : Int) * (135887957365211061792516960547306168975451136705240670912990383349431966077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-269586207887616102489990684534620782487689101189010764309215461376852065024941578069650784788317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH2) = N3.frac (-269586207887616102489990684534620782487689101189010764309215461376852065024941578069650784788317) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-269586207887616102489990684534620782487689101189010764309215461376852065024941578069650784788317 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821546250205887533414613384821673701774578173803744284136683372627424038230471787024631451116216809 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH2)) = N3.frac (821546250205887533414613384821673701774578173803744284136683372627424038230471787024631451116216809) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821546250205887533414613384821673701774578173803744284136683372627424038230471787024631451116216809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821546250205887533414613384821673701774578173803744284136683372627424038230471787024631451116216809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH2)) = q11EdgeS005G022082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P06AtanDown ^ 2) 1 4 q11EdgeS005G022082P06AtanH2 q11EdgeS005G022082P06AtanH1 q11EdgeS005G022082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0068bdb78f6078bf : q11EdgeS005G022082P06AtanH0 = N3.frac (993622918378803375591434014515692763992781521543337455304845907419239251222543891399920198761181424953666865749165754644797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanH0_exact : hsum (-q11EdgeS005G022082P06AtanDown ^ 2) 0 6 = q11EdgeS005G022082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge8 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (-1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P06AtanH0 = N3.frac (993622918378803375591434014515692763992781521543337455304845907419239251222543891399920198761181424953666865749165754644797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0068bdb78f6078bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P06AtanH1 = N3.frac (821546250205887533414613384821673701774578173803744284136683372627424038230471787024631451116216809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_734d72180fbb0927
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1983885938936288609121 : Int) * (821546250205887533414613384821673701774578173803744284136683372627424038230471787024631451116216809 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-543284684656431426094866705466807624155208695913597134957944848910083253939968532493262251671640149155855460342030304963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH1) = N3.frac (-543284684656431426094866705466807624155208695913597134957944848910083253939968532493262251671640149155855460342030304963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-543284684656431426094866705466807624155208695913597134957944848910083253939968532493262251671640149155855460342030304963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993622918378803375591434014515692763992781521543337455304845907419239251222543891399920198761181424953666865749165754644797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH1)) = N3.frac (993622918378803375591434014515692763992781521543337455304845907419239251222543891399920198761181424953666865749165754644797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993622918378803375591434014515692763992781521543337455304845907419239251222543891399920198761181424953666865749165754644797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993622918378803375591434014515692763992781521543337455304845907419239251222543891399920198761181424953666865749165754644797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P06AtanDown ^ 2)) * q11EdgeS005G022082P06AtanH1)) = q11EdgeS005G022082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P06AtanDown ^ 2) 0 5 q11EdgeS005G022082P06AtanH1 q11EdgeS005G022082P06AtanH0 q11EdgeS005G022082P06AtanH1_exact hBridge33
theorem q11EdgeS005G022082P06AtanP0_exact : (q11EdgeS005G022082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G022082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a7156cd98fdb4038 : q11EdgeS005G022082P06AtanP1 = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanP1_exact : (q11EdgeS005G022082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G022082P06AtanP1 = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7156cd98fdb4038
  have hBridge2 : q11EdgeS005G022082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge10 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1983885938936288609121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P06AtanP0 * (q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1983885938936288609121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1983885938936288609121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P06AtanP0 * (q11EdgeS005G022082P06AtanDown ^ 2)) = q11EdgeS005G022082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06AtanDown ^ 2) 0 q11EdgeS005G022082P06AtanP0 q11EdgeS005G022082P06AtanP1 q11EdgeS005G022082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c51bb2041815feff : q11EdgeS005G022082P06AtanP2 = N3.frac (3935803418709119455966097240565736724392641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanP2_exact : (q11EdgeS005G022082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G022082P06AtanP2 = N3.frac (3935803418709119455966097240565736724392641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c51bb2041815feff
  have hBridge2 : q11EdgeS005G022082P06AtanP1 = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7156cd98fdb4038
  have hBridge3 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge10 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1983885938936288609121 : Int) * (1983885938936288609121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3935803418709119455966097240565736724392641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P06AtanP1 * (q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (3935803418709119455966097240565736724392641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3935803418709119455966097240565736724392641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3935803418709119455966097240565736724392641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P06AtanP1 * (q11EdgeS005G022082P06AtanDown ^ 2)) = q11EdgeS005G022082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06AtanDown ^ 2) 1 q11EdgeS005G022082P06AtanP1 q11EdgeS005G022082P06AtanP2 q11EdgeS005G022082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ada0519d1a2426cf : q11EdgeS005G022082P06AtanP3 = N3.frac (7808185060794396109730188765004105642832671847432514355377878561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanP3_exact : (q11EdgeS005G022082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G022082P06AtanP3 = N3.frac (7808185060794396109730188765004105642832671847432514355377878561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ada0519d1a2426cf
  have hBridge2 : q11EdgeS005G022082P06AtanP2 = N3.frac (3935803418709119455966097240565736724392641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c51bb2041815feff
  have hBridge3 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge10 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3935803418709119455966097240565736724392641 : Int) * (1983885938936288609121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7808185060794396109730188765004105642832671847432514355377878561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P06AtanP2 * (q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (7808185060794396109730188765004105642832671847432514355377878561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7808185060794396109730188765004105642832671847432514355377878561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7808185060794396109730188765004105642832671847432514355377878561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P06AtanP2 * (q11EdgeS005G022082P06AtanDown ^ 2)) = q11EdgeS005G022082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06AtanDown ^ 2) 2 q11EdgeS005G022082P06AtanP2 q11EdgeS005G022082P06AtanP3 q11EdgeS005G022082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_babc05a6fa847204 : q11EdgeS005G022082P06AtanP4 = N3.frac (15490548550722392281626182425907643430452662957272196560186110334148195042250334954881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanP4_exact : (q11EdgeS005G022082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G022082P06AtanP4 = N3.frac (15490548550722392281626182425907643430452662957272196560186110334148195042250334954881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_babc05a6fa847204
  have hBridge2 : q11EdgeS005G022082P06AtanP3 = N3.frac (7808185060794396109730188765004105642832671847432514355377878561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ada0519d1a2426cf
  have hBridge3 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge10 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7808185060794396109730188765004105642832671847432514355377878561 : Int) * (1983885938936288609121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15490548550722392281626182425907643430452662957272196560186110334148195042250334954881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P06AtanP3 * (q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (15490548550722392281626182425907643430452662957272196560186110334148195042250334954881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15490548550722392281626182425907643430452662957272196560186110334148195042250334954881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15490548550722392281626182425907643430452662957272196560186110334148195042250334954881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P06AtanP3 * (q11EdgeS005G022082P06AtanDown ^ 2)) = q11EdgeS005G022082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06AtanDown ^ 2) 3 q11EdgeS005G022082P06AtanP3 q11EdgeS005G022082P06AtanP4 q11EdgeS005G022082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_31747ea6155e6f86 : q11EdgeS005G022082P06AtanP5 = N3.frac (30731481456188057946315110076534424756003200119087142489820178524374259162064413479179474308179899780069601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanP5_exact : (q11EdgeS005G022082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G022082P06AtanP5 = N3.frac (30731481456188057946315110076534424756003200119087142489820178524374259162064413479179474308179899780069601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_31747ea6155e6f86
  have hBridge2 : q11EdgeS005G022082P06AtanP4 = N3.frac (15490548550722392281626182425907643430452662957272196560186110334148195042250334954881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_babc05a6fa847204
  have hBridge3 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge10 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15490548550722392281626182425907643430452662957272196560186110334148195042250334954881 : Int) * (1983885938936288609121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (30731481456188057946315110076534424756003200119087142489820178524374259162064413479179474308179899780069601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P06AtanP4 * (q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (30731481456188057946315110076534424756003200119087142489820178524374259162064413479179474308179899780069601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30731481456188057946315110076534424756003200119087142489820178524374259162064413479179474308179899780069601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (30731481456188057946315110076534424756003200119087142489820178524374259162064413479179474308179899780069601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P06AtanP4 * (q11EdgeS005G022082P06AtanDown ^ 2)) = q11EdgeS005G022082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06AtanDown ^ 2) 4 q11EdgeS005G022082P06AtanP4 q11EdgeS005G022082P06AtanP5 q11EdgeS005G022082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec76fa2e982664bd : q11EdgeS005G022082P06AtanP6 = N3.frac (60967753943612787272065826270924275147098258213930973416681682529143758852773542259265895481661976040267086163301278516863430721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanP6_exact : (q11EdgeS005G022082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G022082P06AtanP6 = N3.frac (60967753943612787272065826270924275147098258213930973416681682529143758852773542259265895481661976040267086163301278516863430721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec76fa2e982664bd
  have hBridge2 : q11EdgeS005G022082P06AtanP5 = N3.frac (30731481456188057946315110076534424756003200119087142489820178524374259162064413479179474308179899780069601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_31747ea6155e6f86
  have hBridge3 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44540834511 : Int) * (44540834511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1983885938936288609121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P06AtanDown ^ 2) = (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanDown) := pow_two q11EdgeS005G022082P06AtanDown
  have hBridge10 : (q11EdgeS005G022082P06AtanDown ^ 2) = N3.frac (1983885938936288609121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30731481456188057946315110076534424756003200119087142489820178524374259162064413479179474308179899780069601 : Int) * (1983885938936288609121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (60967753943612787272065826270924275147098258213930973416681682529143758852773542259265895481661976040267086163301278516863430721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P06AtanP5 * (q11EdgeS005G022082P06AtanDown ^ 2)) = N3.frac (60967753943612787272065826270924275147098258213930973416681682529143758852773542259265895481661976040267086163301278516863430721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60967753943612787272065826270924275147098258213930973416681682529143758852773542259265895481661976040267086163301278516863430721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (60967753943612787272065826270924275147098258213930973416681682529143758852773542259265895481661976040267086163301278516863430721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P06AtanP5 * (q11EdgeS005G022082P06AtanDown ^ 2)) = q11EdgeS005G022082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P06AtanDown ^ 2) 5 q11EdgeS005G022082P06AtanP5 q11EdgeS005G022082P06AtanP6 q11EdgeS005G022082P06AtanP5_exact hBridge19
def q11EdgeS005G022082P06AtanSeries : QI := ⟨((695541352068536179297387630440160552595982733669145372361733454665239773018155928552479361252470662308016156690731267426142095772563921811224364238741362782961 : Rat) / (5005 * 2 ^ 520)), ((695541352084160532882696243518790529909466478823837186627212585016835213332841396692909003325378514883353960392481307955507920840786368177336066816165642685711 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G022082P06AtanShifted : QI := ⟨((1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401 : Rat) / (477313995361328125 * 2 ^ 520)), ((1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G022082P06AtanPositive : QI := ⟨((1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401 : Rat) / (477313995361328125 * 2 ^ 520)), ((1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G022082P06AtanValue : QI := ⟨((-94006680721 : Rat) / 137438953472), ((-376026722883 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_25b4aa73d4553ccc : q11EdgeS005G022082P06AtanSeries.lo = N3.frac (695541352068536179297387630440160552595982733669145372361733454665239773018155928552479361252470662308016156690731267426142095772563921811224364238741362782961) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e48a8ad35c0ad955 : q11EdgeS005G022082P06AtanSeries.hi = N3.frac (695541352084160532882696243518790529909466478823837186627212585016835213332841396692909003325378514883353960392481307955507920840786368177336066816165642685711) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanSeries_exact : atser q11EdgeS005G022082P06AtanRatio = q11EdgeS005G022082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082P06AtanRatio q11EdgeS005G022082P06AtanDown q11EdgeS005G022082P06AtanUp q11EdgeS005G022082P06AtanH0 q11EdgeS005G022082P06AtanP6 q11EdgeS005G022082P06AtanSeries
    q11EdgeS005G022082P06AtanDown_exact q11EdgeS005G022082P06AtanUp_exact q11EdgeS005G022082P06AtanH0_exact q11EdgeS005G022082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P06AtanDown = N3.frac (44540834511) (1099511627776) := by simp only [q11EdgeS005G022082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P06AtanUp = N3.frac (2783802157) (68719476736) := by simp only [q11EdgeS005G022082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P06AtanH0 = N3.frac (993622918378803375591434014515692763992781521543337455304845907419239251222543891399920198761181424953666865749165754644797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0068bdb78f6078bf
  have hBridge7 : q11EdgeS005G022082P06AtanP6 = N3.frac (60967753943612787272065826270924275147098258213930973416681682529143758852773542259265895481661976040267086163301278516863430721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec76fa2e982664bd
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (44540834511 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G022082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (44540834511 : Int) * (993622918378803375591434014515692763992781521543337455304845907419239251222543891399920198761181424953666865749165754644797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (44256793973847141562426239189719843213522661349640574911361000618715962586218881899277801691628009059708441709957645913942332764189267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanH0) = N3.frac (44256793973847141562426239189719843213522661349640574911361000618715962586218881899277801691628009059708441709957645913942332764189267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44540834511 : Int) * (60967753943612787272065826270924275147098258213930973416681682529143758852773542259265895481661976040267086163301278516863430721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2715554638909824783348531101031714390339533700963045921729559068295632097589877559129227306994928710050783357039780167854333590531774412431 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanP6) = N3.frac (2715554638909824783348531101031714390339533700963045921729559068295632097589877559129227306994928710050783357039780167854333590531774412431) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2715554638909824783348531101031714390339533700963045921729559068295632097589877559129227306994928710050783357039780167854333590531774412431 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2715554638909824783348531101031714390339533700963045921729559068295632097589877559129227306994928710050783357039780167854333590531774412431 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanP6) / (13 : Rat)) = N3.frac (2715554638909824783348531101031714390339533700963045921729559068295632097589877559129227306994928710050783357039780167854333590531774412431) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((44256793973847141562426239189719843213522661349640574911361000618715962586218881899277801691628009059708441709957645913942332764189267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2715554638909824783348531101031714390339533700963045921729559068295632097589877559129227306994928710050783357039780167854333590531774412431 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (695541352068536179297387630440160552595982733669145372361733454665239773018155928552479361252470662308016156690731267426142095772563921811224364238741362782961 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanH0) - ((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanP6) / (13 : Rat))) = N3.frac (695541352068536179297387630440160552595982733669145372361733454665239773018155928552479361252470662308016156690731267426142095772563921811224364238741362782961) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((44256793973847141562426239189719843213522661349640574911361000618715962586218881899277801691628009059708441709957645913942332764189267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2715554638909824783348531101031714390339533700963045921729559068295632097589877559129227306994928710050783357039780167854333590531774412431 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (695541352068536181388364702400725635774351681463565452923174404406785132749916411140116076396676382837521183076826374165245280693194651059061228948207660354831 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanH0) + ((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanP6) / (13 : Rat))) = N3.frac (695541352068536181388364702400725635774351681463565452923174404406785132749916411140116076396676382837521183076826374165245280693194651059061228948207660354831) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2783802157 : Int) * 1099511627776 - (44540834511 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082P06AtanUp - q11EdgeS005G022082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((695541352068536181388364702400725635774351681463565452923174404406785132749916411140116076396676382837521183076826374165245280693194651059061228948207660354831 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (695541352084160532882696243518790529909466478823837186627212585016835213332841396692909003325378514883353960392481307955507920840786368177336066816165642685711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanH0) + ((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P06AtanUp - q11EdgeS005G022082P06AtanDown)) = N3.frac (695541352084160532882696243518790529909466478823837186627212585016835213332841396692909003325378514883353960392481307955507920840786368177336066816165642685711) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G022082P06AtanSeries.lo = N3.frac (695541352068536179297387630440160552595982733669145372361733454665239773018155928552479361252470662308016156690731267426142095772563921811224364238741362782961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25b4aa73d4553ccc
  have hBridge52 : q11EdgeS005G022082P06AtanSeries.hi = N3.frac (695541352084160532882696243518790529909466478823837186627212585016835213332841396692909003325378514883353960392481307955507920840786368177336066816165642685711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e48a8ad35c0ad955
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (695541352068536179297387630440160552595982733669145372361733454665239773018155928552479361252470662308016156690731267426142095772563921811224364238741362782961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (695541352068536179297387630440160552595982733669145372361733454665239773018155928552479361252470662308016156690731267426142095772563921811224364238741362782961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanH0) - ((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanP6) / (13 : Rat))) = q11EdgeS005G022082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (695541352084160532882696243518790529909466478823837186627212585016835213332841396692909003325378514883353960392481307955507920840786368177336066816165642685711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (695541352084160532882696243518790529909466478823837186627212585016835213332841396692909003325378514883353960392481307955507920840786368177336066816165642685711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanH0) + ((q11EdgeS005G022082P06AtanDown * q11EdgeS005G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P06AtanUp - q11EdgeS005G022082P06AtanDown)) = q11EdgeS005G022082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_48584bc27e65fe4a : q11EdgeS005G022082P06AtanShifted.lo = N3.frac (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bdae19595c6f00b : q11EdgeS005G022082P06AtanShifted.hi = N3.frac (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanShifted_exact : atanS q11EdgeS005G022082P06AtanReduced = q11EdgeS005G022082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082P06AtanReduced q11EdgeS005G022082P06AtanRatio q11EdgeS005G022082P06AtanIndex q11EdgeS005G022082P06AtanSeries q11EdgeS005G022082P06AtanShifted
    q11EdgeS005G022082P06AtanIndex_exact q11EdgeS005G022082P06AtanRatio_exact q11EdgeS005G022082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P06AtanSeries.lo = N3.frac (695541352068536179297387630440160552595982733669145372361733454665239773018155928552479361252470662308016156690731267426142095772563921811224364238741362782961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25b4aa73d4553ccc
  have hBridge9 : q11EdgeS005G022082P06AtanSeries.hi = N3.frac (695541352084160532882696243518790529909466478823837186627212585016835213332841396692909003325378514883353960392481307955507920840786368177336066816165642685711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e48a8ad35c0ad955
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (695541352068536179297387630440160552595982733669145372361733454665239773018155928552479361252470662308016156690731267426142095772563921811224364238741362782961 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G022082P06AtanSeries.lo) = N3.frac (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (695541352084160532882696243518790529909466478823837186627212585016835213332841396692909003325378514883353960392481307955507920840786368177336066816165642685711 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G022082P06AtanSeries.hi) = N3.frac (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082P06AtanShifted.lo = N3.frac (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48584bc27e65fe4a
  have hBridge21 : q11EdgeS005G022082P06AtanShifted.hi = N3.frac (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bdae19595c6f00b
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G022082P06AtanSeries.lo) = q11EdgeS005G022082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G022082P06AtanSeries.hi) = q11EdgeS005G022082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_666360055057a9f3 : q11EdgeS005G022082P06AtanPositive.lo = N3.frac (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5fd061405d1f9ed : q11EdgeS005G022082P06AtanPositive.hi = N3.frac (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P06AtanPositive_exact : atanP q11EdgeS005G022082P06AtanMagnitude = q11EdgeS005G022082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082P06AtanMagnitude q11EdgeS005G022082P06AtanReduced q11EdgeS005G022082P06AtanShifted q11EdgeS005G022082P06AtanPositive
    q11EdgeS005G022082P06AtanReduced_exact q11EdgeS005G022082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P06AtanMagnitude = N3.frac (424593604532881845173) (520795031762500000000) := by simp only [q11EdgeS005G022082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (424593604532881845173 : Int) * 1 ≤ (1 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P06AtanShifted.lo = N3.frac (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48584bc27e65fe4a
  have hBridge10 : q11EdgeS005G022082P06AtanShifted.hi = N3.frac (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bdae19595c6f00b
  have hBridge11 : q11EdgeS005G022082P06AtanPositive.lo = N3.frac (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_666360055057a9f3
  have hBridge12 : q11EdgeS005G022082P06AtanPositive.hi = N3.frac (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5fd061405d1f9ed
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G022082P06AtanShifted.lo = q11EdgeS005G022082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G022082P06AtanShifted.hi = q11EdgeS005G022082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G022082P06AtanValue_exact : atanI q11EdgeS005G022082P06AtanArgument = q11EdgeS005G022082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082P06AtanArgument q11EdgeS005G022082P06AtanMagnitude q11EdgeS005G022082P06AtanPositive q11EdgeS005G022082P06AtanValue
    q11EdgeS005G022082P06AtanMagnitude_exact q11EdgeS005G022082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P06AtanArgument = N3.frac (-424593604532881845173) (520795031762500000000) := by simp only [q11EdgeS005G022082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-424593604532881845173 : Int) * 1 < (0 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P06AtanPositive.lo = N3.frac (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_666360055057a9f3
  have hBridge10 : q11EdgeS005G022082P06AtanPositive.hi = N3.frac (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5fd061405d1f9ed
  have hBridge11 : (-q11EdgeS005G022082P06AtanPositive.hi) = N3.frac (-1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-752053445768 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1515922044240787177126548633503726448014633520322002148122953741601310397499906122912136857996811099606580387266839449137477376713972003470223041460630294771383878386697895936 rfl
  have hInt14 : (-1120600450438306661458379170297433090400254938800048073150805512406814616163118054290106413922167556406965525731593890134998133714661739512937401977132573566190543796645775839 : Int) * 1099511627776 < ((-752053445768 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 122409955011231828815052809758486927669795823722551779013433588130804567600633491806939823212303931047438398139004366402635860187243635752967886597852393228616121613302104063 rfl
  have hBridge15 : (rdn (-q11EdgeS005G022082P06AtanPositive.hi)) = N3.frac (-752053445768) 1099511627776 := root129_rdn_cert (-752053445768 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G022082P06AtanPositive.lo) = N3.frac (-1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-752053445766 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1515922265296989681273793731065205846740283696092779405910107874103900907755061512118066362267181245105184550875853904888667898299283418158176203328225016249802289994293837823 rfl
  have hInt19 : (-1120600450436816606984264965011110799204840781704673679612168742903201710460365453339193798728861540739453155698090803038478996419179139566595925503096016291954726220638074401 : Int) * 1099511627776 ≤ (-752053445766 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 122409733955029324667807712197007528944145647951774521226279455628214057345478102601010318941933785548834234529989910651445338601932221065014724730257671750197710005706162176 rfl
  have hBridge20 : (rup (-q11EdgeS005G022082P06AtanPositive.lo)) = N3.frac (-752053445766) 1099511627776 := root129_rup_cert (-752053445766 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G022082P06AtanValue.lo = N3.frac (-94006680721) (137438953472) := by simp only [q11EdgeS005G022082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G022082P06AtanValue.hi = N3.frac (-376026722883) (549755813888) := by simp only [q11EdgeS005G022082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-752053445768 : Int) * 137438953472 = (-94006680721 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G022082P06AtanPositive.hi)) = q11EdgeS005G022082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-752053445766 : Int) * 549755813888 = (-376026722883 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G022082P06AtanPositive.lo)) = q11EdgeS005G022082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G022082P06 : EV := ⟨⟨((19015078743 : Rat) / 549755813888), ((19015078745 : Rat) / 549755813888)⟩, ⟨((246521946225 : Rat) / 2199023255552), ((246521946229 : Rat) / 2199023255552)⟩, ⟨((-94006680721 : Rat) / 137438953472), ((-376026722883 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G022082P06AtU_exact : edge q11EdgeS005G022082P06U q11EdgeS005G022082Y = q11EdgeS005G022082P06 := by
  refine q11Edge082_exact q11EdgeS005G022082P06U q11EdgeS005G022082Y q11EdgeS005G022082P06LogArgument q11EdgeS005G022082P06AtanArgument q11EdgeS005G022082P06LogValue q11EdgeS005G022082P06AtanValue q11EdgeS005G022082P06
    q11EdgeS005G022082P06LogArgument_exact q11EdgeS005G022082P06AtanArgument_exact q11EdgeS005G022082P06LogValue_exact q11EdgeS005G022082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P06U = N3.frac (-1273780813598645535519) (1802050350894318845000) := by simp only [q11EdgeS005G022082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-1273780813598645535519 : Int) * 1 < (0 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G022082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082P06LogValue.lo = N3.frac (246521946225) (1099511627776) := by simp only [q11EdgeS005G022082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082P06LogValue.hi = N3.frac (246521946229) (1099511627776) := by simp only [q11EdgeS005G022082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (246521946225 : Int) * (2199023255552 : Int) = (246521946225 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.lo) = N3.frac (246521946225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (246521946229 : Int) * (2199023255552 : Int) = (246521946229 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.hi) = N3.frac (246521946229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082P06AtanValue.lo = N3.frac (-94006680721) (137438953472) := by simp only [q11EdgeS005G022082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082P06AtanValue.hi = N3.frac (-376026722883) (549755813888) := by simp only [q11EdgeS005G022082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((246521946229 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1952501309323 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1952501309323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1273780813598645535519 : Int) * (-1952501309323 : Int) * (3962750629292248981233404477440000 : Int) = (2487058706341871611520216002343637 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.hi) - (1 : Rat))) = N3.frac (2487058706341871611520216002343637) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1547949464567284758294298624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (-94006680721 : Int) * (1547949464567284758294298624 : Int) = (-917966480099632338764296875 : Int) * 360410070178863769 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082P06AtanValue.lo) = N3.frac (-917966480099632338764296875) (1547949464567284758294298624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1547949464567284758294298624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2487058706341871611520216002343637 : Int) * 1547949464567284758294298624 + (-917966480099632338764296875 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (137064517286812824283616002343637 : Int) * 3962750629292248981233404477440000 * 1547949464567284758294298624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P06AtanValue.lo)) = N3.frac (137064517286812824283616002343637) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((246521946225 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1952501309327 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1952501309327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1273780813598645535519 : Int) * (-1952501309327 : Int) * (3962750629292248981233404477440000 : Int) = (2487058706346966734774610584485713 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.lo) - (1 : Rat))) = N3.frac (2487058706346966734774610584485713) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (-376026722883 : Int) * (6191797858269139033177194496 : Int) = (-3671865920388764448211640625 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082P06AtanValue.hi) = N3.frac (-3671865920388764448211640625) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2487058706346966734774610584485713 : Int) * 6191797858269139033177194496 + (-3671865920388764448211640625 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (137064517298157487919160584485713 : Int) * 3962750629292248981233404477440000 * 6191797858269139033177194496 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P06AtanValue.hi)) = N3.frac (137064517298157487919160584485713) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt79 : (38030157486 : Int) * 3962750629292248981233404477440000 ≤ (137064517286812824283616002343637 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (137064517286812824283616002343637 : Int) * 1099511627776 < ((38030157486 : Int)+1) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P06AtanValue.lo))) = N3.frac (38030157486) 1099511627776 := root129_rdn_cert (38030157486 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt83 : ((38030157490 : Int)-1) * 3962750629292248981233404477440000 < (137064517298157487919160584485713 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (137064517298157487919160584485713 : Int) * 1099511627776 ≤ (38030157490 : Int) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P06AtanValue.hi))) = N3.frac (38030157490) 1099511627776 := root129_rup_cert (38030157490 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082P06.g.lo = N3.frac (19015078743) (549755813888) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (38030157486 : Int) * 549755813888 = (19015078743 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P06AtanValue.lo))) = q11EdgeS005G022082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082P06.g.hi = N3.frac (19015078745) (549755813888) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (38030157490 : Int) * 549755813888 = (19015078745 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P06AtanValue.hi))) = q11EdgeS005G022082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082P06.l.lo = N3.frac (246521946225) (2199023255552) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (246521946225 : Int) * 2199023255552 = (246521946225 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.lo) = q11EdgeS005G022082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082P06.l.hi = N3.frac (246521946229) (2199023255552) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (246521946229 : Int) * 2199023255552 = (246521946229 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P06LogValue.hi) = q11EdgeS005G022082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082P06.a.lo = N3.frac (-94006680721) (137438953472) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-94006680721 : Int) * 137438953472 = (-94006680721 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082P06AtanValue.lo = q11EdgeS005G022082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082P06.a.hi = N3.frac (-376026722883) (549755813888) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-376026722883 : Int) * 549755813888 = (-376026722883 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082P06AtanValue.hi = q11EdgeS005G022082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082P06_exact : edge (q11EdgeS005G022082X - pinnedEdge 6) q11EdgeS005G022082Y = q11EdgeS005G022082P06 := by
  rw [q11EdgeS005G022082P06U_exact]
  exact q11EdgeS005G022082P06AtU_exact

end Li2Lean.P0.Q11Data
end
