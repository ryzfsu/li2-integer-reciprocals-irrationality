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

def q11EdgeS005G022082F04U : Rat := ((8637496116320108111981 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082F04LogArgument : Rat := ((77047386345421481058682086584948040435744361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082F04AtanArgument : Rat := ((8637496116320108111981 : Rat) / 1562385095287500000000)
theorem q11EdgeS005G022082F04U_exact : q11EdgeS005G022082X + frequencyEdge 4 = q11EdgeS005G022082F04U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 2 + (9 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (8637496116320108111981 : Int) * 1802050350894318845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X + frequencyEdge 4) = N3.frac (8637496116320108111981) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082F04U = N3.frac (8637496116320108111981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8637496116320108111981 : Int) * 1802050350894318845000 = (8637496116320108111981 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X + frequencyEdge 4) = q11EdgeS005G022082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082F04LogArgument_exact : q11EdgeS005G022082F04U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082F04LogArgument := by
  have hBridge1 : q11EdgeS005G022082F04U = N3.frac (8637496116320108111981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8637496116320108111981 : Int) * (8637496116320108111981 : Int) * (3247385467158337676087497696522134025000000 : Int) = (74606339159444950603974430334948040435744361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F04U * q11EdgeS005G022082F04U) = N3.frac (74606339159444950603974430334948040435744361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04U ^ 2) = (q11EdgeS005G022082F04U * q11EdgeS005G022082F04U) := pow_two q11EdgeS005G022082F04U
  have hBridge8 : (q11EdgeS005G022082F04U ^ 2) = N3.frac (74606339159444950603974430334948040435744361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74606339159444950603974430334948040435744361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (77047386345421481058682086584948040435744361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082F04U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (77047386345421481058682086584948040435744361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082F04LogArgument = N3.frac (77047386345421481058682086584948040435744361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (77047386345421481058682086584948040435744361 : Int) * 3247385467158337676087497696522134025000000 = (77047386345421481058682086584948040435744361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082F04U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082F04AtanArgument_exact : q11EdgeS005G022082F04U / q11EdgeS005G022082Y = q11EdgeS005G022082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G022082F04U = N3.frac (8637496116320108111981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8637496116320108111981 : Int) * 360410070178863769 * (1562385095287500000000 : Int) = (8637496116320108111981 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F04U / q11EdgeS005G022082Y) = N3.frac (8637496116320108111981) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082F04AtanArgument = N3.frac (8637496116320108111981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8637496116320108111981 : Int) * 1562385095287500000000 = (8637496116320108111981 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082F04U / q11EdgeS005G022082Y) = q11EdgeS005G022082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082F04LogK : Int := 5
def q11EdgeS005G022082F04LogDown : Rat := ((815218292851 : Rat) / 1099511627776)
def q11EdgeS005G022082F04LogUp : Rat := ((203804573213 : Rat) / 274877906944)
def q11EdgeS005G022082F04LogY : Rat := ((-284293334925 : Rat) / 1914729920627)
theorem q11EdgeS005G022082F04LogK_exact : logRed q11EdgeS005G022082F04LogArgument = q11EdgeS005G022082F04LogK := by
  have hBridge1 : q11EdgeS005G022082F04LogArgument = N3.frac (77047386345421481058682086584948040435744361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (281041555138627540384403183142933552769241 : Int) * 77047386345421481058682086584948040435744361 + (-6667984905663838950443380115823531400879228 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082F04LogArgument.num = (77047386345421481058682086584948040435744361 : Int) ∧ q11EdgeS005G022082F04LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (281041555138627540384403183142933552769241) (-6667984905663838950443380115823531400879228) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 77047386345421481058682086584948040435744361 := by decide +kernel
  have hInt6 : (77047386345421481058682086584948040435744361 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 77047386345421481058682086584948040435744361 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3247385467158337676087497696522134025000000 := by decide +kernel
  have hInt9 : (3247385467158337676087497696522134025000000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3247385467158337676087497696522134025000000 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51958167474533402817399963144354144400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77047386345421481058682086584948040435744361 : Int) * 1 * (51958167474533402817399963144354144400000000 : Int) = (77047386345421481058682086584948040435744361 : Int) * 3247385467158337676087497696522134025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F04LogArgument / pow2z (4 : Int)) = N3.frac (77047386345421481058682086584948040435744361) (51958167474533402817399963144354144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (51958167474533402817399963144354144400000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 51958167474533402817399963144354144400000000 < (77047386345421481058682086584948040435744361 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G022082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 141 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 77047386345421481058682086584948040435744361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G022082F04LogArgument (4) he hBridge42
theorem q11EdgeS005G022082F04LogDown_exact : rdn (q11EdgeS005G022082F04LogArgument / pow2z q11EdgeS005G022082F04LogK) = q11EdgeS005G022082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G022082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F04LogArgument = N3.frac (77047386345421481058682086584948040435744361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (103916334949066805634799926288708288800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (77047386345421481058682086584948040435744361 : Int) * 1 * (103916334949066805634799926288708288800000000 : Int) = (77047386345421481058682086584948040435744361 : Int) * 3247385467158337676087497696522134025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F04LogArgument / pow2z q11EdgeS005G022082F04LogK) = N3.frac (77047386345421481058682086584948040435744361) (103916334949066805634799926288708288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103916334949066805634799926288708288800000000 : Nat) := by decide +kernel
  have hInt17 : (815218292851 : Int) * 103916334949066805634799926288708288800000000 ≤ (77047386345421481058682086584948040435744361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (77047386345421481058682086584948040435744361 : Int) * 1099511627776 < ((815218292851 : Int)+1) * 103916334949066805634799926288708288800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082F04LogArgument / pow2z q11EdgeS005G022082F04LogK)) = N3.frac (815218292851) 1099511627776 := root129_rdn_cert (815218292851 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082F04LogDown = N3.frac (815218292851) (1099511627776) := by simp only [q11EdgeS005G022082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (815218292851 : Int) * 1099511627776 = (815218292851 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082F04LogArgument / pow2z q11EdgeS005G022082F04LogK)) = q11EdgeS005G022082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082F04LogUp_exact : rup (q11EdgeS005G022082F04LogArgument / pow2z q11EdgeS005G022082F04LogK) = q11EdgeS005G022082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G022082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F04LogArgument = N3.frac (77047386345421481058682086584948040435744361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (103916334949066805634799926288708288800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (77047386345421481058682086584948040435744361 : Int) * 1 * (103916334949066805634799926288708288800000000 : Int) = (77047386345421481058682086584948040435744361 : Int) * 3247385467158337676087497696522134025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F04LogArgument / pow2z q11EdgeS005G022082F04LogK) = N3.frac (77047386345421481058682086584948040435744361) (103916334949066805634799926288708288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103916334949066805634799926288708288800000000 : Nat) := by decide +kernel
  have hInt17 : ((815218292852 : Int)-1) * 103916334949066805634799926288708288800000000 < (77047386345421481058682086584948040435744361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (77047386345421481058682086584948040435744361 : Int) * 1099511627776 ≤ (815218292852 : Int) * 103916334949066805634799926288708288800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082F04LogArgument / pow2z q11EdgeS005G022082F04LogK)) = N3.frac (815218292852) 1099511627776 := root129_rup_cert (815218292852 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082F04LogUp = N3.frac (203804573213) (274877906944) := by simp only [q11EdgeS005G022082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (815218292852 : Int) * 274877906944 = (203804573213 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082F04LogArgument / pow2z q11EdgeS005G022082F04LogK)) = q11EdgeS005G022082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082F04LogY_exact : logCoordinate q11EdgeS005G022082F04LogDown = q11EdgeS005G022082F04LogY := by
  have hBridge1 : q11EdgeS005G022082F04LogDown = N3.frac (815218292851) (1099511627776) := by simp only [q11EdgeS005G022082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((815218292851 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-284293334925 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082F04LogDown - (1 : Rat)) = N3.frac (-284293334925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((815218292851 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1914729920627 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082F04LogDown + (1 : Rat)) = N3.frac (1914729920627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-284293334925 : Int) * 1099511627776 * (1914729920627 : Int) = (-284293334925 : Int) * 1099511627776 * (1914729920627 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082F04LogDown - (1 : Rat)) / (q11EdgeS005G022082F04LogDown + (1 : Rat))) = N3.frac (-284293334925) (1914729920627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082F04LogDown = ((q11EdgeS005G022082F04LogDown - (1 : Rat)) / (q11EdgeS005G022082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082F04LogDown = N3.frac (-284293334925) (1914729920627) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-284293334925 : Int) * 1914729920627 = (-284293334925 : Int) * 1914729920627 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082F04LogDown = q11EdgeS005G022082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082F04LogH0 : Rat := ((51379310369333662001467271740875063047872329080521560619775753231897352506260968711234529813644554607673077308346650026676348 : Rat) / 50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973)
def q11EdgeS005G022082F04LogH1 : Rat := ((14097710979947451846539889526117730949676782627995941436572666881078310892719047342121578357661469837 : Rat) / 41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511)
def q11EdgeS005G022082F04LogH2 : Rat := ((3855128047657081530679553784673921406414286833194564367460148348392275224928 : Rat) / 18971683582273566658597507592694428703958947790262610764945661108333867390265)
def q11EdgeS005G022082F04LogH3 : Rat := ((150431329291584363641741435689130441031121955424551 : Rat) / 1034953459621164972777850811645707493949837304499357)
def q11EdgeS005G022082F04LogH4 : Rat := ((41055501660932058943605044 : Rat) / 362952876225483494287239771)
def q11EdgeS005G022082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082F04LogP1 : Rat := ((80822700282778224755625 : Rat) / 3666190668944277720073129)
def q11EdgeS005G022082F04LogP2 : Rat := ((6532308880999799331876429770942767590969140625 : Rat) / 13440954021054090555556504047346850570777107850641)
def q11EdgeS005G022082F04LogP3 : Rat := ((527958842843577190384975618077852790411671432679828285669806884765625 : Rat) / 49277100213697575736616902838167347283010254000682105882975743138529525689)
def q11EdgeS005G022082F04LogP4 : Rat := ((42671059316788850508668537214872168771610103918186148943761730470714569343743921051025390625 : Rat) / 180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881)
def q11EdgeS005G022082F04LogP5 : Rat := ((3448790237909476630050488308847809558889333651200332994724976486211249241003919324813157804838861184024810791015625 : Rat) / 662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649)
def q11EdgeS005G022082F04LogP6 : Rat := ((278740539736729037858152999175044250525892248616944433898376729697287772382525376999387900756680261514096213201456204285681247711181640625 : Rat) / 2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721)
theorem q11EdgeS005G022082F04LogH6_exact : hsum (q11EdgeS005G022082F04LogY ^ 2) 6 0 = q11EdgeS005G022082F04LogH6 := by
  have hBridge1 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge8 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082F04LogH5_exact : hsum (q11EdgeS005G022082F04LogY ^ 2) 5 1 = q11EdgeS005G022082F04LogH5 := by
  have hBridge1 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge8 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80822700282778224755625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3666190668944277720073129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH6)) = q11EdgeS005G022082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 5 0 q11EdgeS005G022082F04LogH6 q11EdgeS005G022082F04LogH5 q11EdgeS005G022082F04LogH6_exact hBridge32
theorem q11EdgeS005G022082F04LogH4_exact : hsum (q11EdgeS005G022082F04LogY ^ 2) 4 2 = q11EdgeS005G022082F04LogH4 := by
  have hBridge1 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge8 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F04LogH4 = N3.frac (41055501660932058943605044) (362952876225483494287239771) := by simp only [q11EdgeS005G022082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40328097358387054920804419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80822700282778224755625 : Int) * (1 : Int) * (40328097358387054920804419 : Int) = (80822700282778224755625 : Int) * 3666190668944277720073129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH5) = N3.frac (80822700282778224755625) (40328097358387054920804419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40328097358387054920804419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (362952876225483494287239771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40328097358387054920804419 + (80822700282778224755625 : Int) * 9) * (362952876225483494287239771 : Int) = (41055501660932058943605044 : Int) * 9 * 40328097358387054920804419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH5)) = N3.frac (41055501660932058943605044) (362952876225483494287239771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362952876225483494287239771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (362952876225483494287239771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41055501660932058943605044 : Int) * 362952876225483494287239771 = (41055501660932058943605044 : Int) * 362952876225483494287239771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH5)) = q11EdgeS005G022082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 4 1 q11EdgeS005G022082F04LogH5 q11EdgeS005G022082F04LogH4 q11EdgeS005G022082F04LogH5_exact hBridge32
theorem q11EdgeS005G022082F04LogH3_exact : hsum (q11EdgeS005G022082F04LogY ^ 2) 3 3 = q11EdgeS005G022082F04LogH3 := by
  have hBridge1 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge8 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F04LogH3 = N3.frac (150431329291584363641741435689130441031121955424551) (1034953459621164972777850811645707493949837304499357) := by simp only [q11EdgeS005G022082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F04LogH4 = N3.frac (41055501660932058943605044) (362952876225483494287239771) := by simp only [q11EdgeS005G022082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (362952876225483494287239771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (147850494231594996111121544520815356278548186357051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80822700282778224755625 : Int) * (41055501660932058943605044 : Int) * (147850494231594996111121544520815356278548186357051 : Int) = (368690722855623932945698738330726393224824152500 : Int) * 3666190668944277720073129 * 362952876225483494287239771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH4) = N3.frac (368690722855623932945698738330726393224824152500) (147850494231594996111121544520815356278548186357051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (147850494231594996111121544520815356278548186357051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1034953459621164972777850811645707493949837304499357 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 147850494231594996111121544520815356278548186357051 + (368690722855623932945698738330726393224824152500 : Int) * 7) * (1034953459621164972777850811645707493949837304499357 : Int) = (150431329291584363641741435689130441031121955424551 : Int) * 7 * 147850494231594996111121544520815356278548186357051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH4)) = N3.frac (150431329291584363641741435689130441031121955424551) (1034953459621164972777850811645707493949837304499357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1034953459621164972777850811645707493949837304499357 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1034953459621164972777850811645707493949837304499357 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (150431329291584363641741435689130441031121955424551 : Int) * 1034953459621164972777850811645707493949837304499357 = (150431329291584363641741435689130441031121955424551 : Int) * 1034953459621164972777850811645707493949837304499357 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH4)) = q11EdgeS005G022082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 3 2 q11EdgeS005G022082F04LogH4 q11EdgeS005G022082F04LogH3 q11EdgeS005G022082F04LogH4_exact hBridge32
theorem q11EdgeS005G022082F04LogH2_exact : hsum (q11EdgeS005G022082F04LogY ^ 2) 2 4 = q11EdgeS005G022082F04LogH2 := by
  have hBridge1 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge8 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F04LogH2 = N3.frac (3855128047657081530679553784673921406414286833194564367460148348392275224928) (18971683582273566658597507592694428703958947790262610764945661108333867390265) := by simp only [q11EdgeS005G022082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F04LogH3 = N3.frac (150431329291584363641741435689130441031121955424551) (1034953459621164972777850811645707493949837304499357) := by simp only [q11EdgeS005G022082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1034953459621164972777850811645707493949837304499357 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3794336716454713331719501518538885740791789558052522152989132221666773478053 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80822700282778224755625 : Int) * (150431329291584363641741435689130441031121955424551 : Int) * (3794336716454713331719501518538885740791789558052522152989132221666773478053 : Int) = (12158266240473639792010453227007133124499455028408442894203225345100349375 : Int) * 3666190668944277720073129 * 1034953459621164972777850811645707493949837304499357 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH3) = N3.frac (12158266240473639792010453227007133124499455028408442894203225345100349375) (3794336716454713331719501518538885740791789558052522152989132221666773478053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3794336716454713331719501518538885740791789558052522152989132221666773478053 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18971683582273566658597507592694428703958947790262610764945661108333867390265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3794336716454713331719501518538885740791789558052522152989132221666773478053 + (12158266240473639792010453227007133124499455028408442894203225345100349375 : Int) * 5) * (18971683582273566658597507592694428703958947790262610764945661108333867390265 : Int) = (3855128047657081530679553784673921406414286833194564367460148348392275224928 : Int) * 5 * 3794336716454713331719501518538885740791789558052522152989132221666773478053 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH3)) = N3.frac (3855128047657081530679553784673921406414286833194564367460148348392275224928) (18971683582273566658597507592694428703958947790262610764945661108333867390265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18971683582273566658597507592694428703958947790262610764945661108333867390265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18971683582273566658597507592694428703958947790262610764945661108333867390265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3855128047657081530679553784673921406414286833194564367460148348392275224928 : Int) * 18971683582273566658597507592694428703958947790262610764945661108333867390265 = (3855128047657081530679553784673921406414286833194564367460148348392275224928 : Int) * 18971683582273566658597507592694428703958947790262610764945661108333867390265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH3)) = q11EdgeS005G022082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 2 3 q11EdgeS005G022082F04LogH3 q11EdgeS005G022082F04LogH2 q11EdgeS005G022082F04LogH3_exact hBridge32
theorem q11EdgeS005G022082F04LogH1_exact : hsum (q11EdgeS005G022082F04LogY ^ 2) 1 5 = q11EdgeS005G022082F04LogH1 := by
  have hBridge1 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge8 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F04LogH1 = N3.frac (14097710979947451846539889526117730949676782627995941436572666881078310892719047342121578357661469837) (41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511) := by simp only [q11EdgeS005G022082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F04LogH2 = N3.frac (3855128047657081530679553784673921406414286833194564367460148348392275224928) (18971683582273566658597507592694428703958947790262610764945661108333867390265) := by simp only [q11EdgeS005G022082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18971683582273566658597507592694428703958947790262610764945661108333867390265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13910761864698939685168844098746403202706877993956613185088030893957724182487789119254626356836537837 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80822700282778224755625 : Int) * (3855128047657081530679553784673921406414286833194564367460148348392275224928 : Int) * (13910761864698939685168844098746403202706877993956613185088030893957724182487789119254626356836537837 : Int) = (62316371749504053790348475790442582323301544679776083828211995706862236743752740955650666941644000 : Int) * 3666190668944277720073129 * 18971683582273566658597507592694428703958947790262610764945661108333867390265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH2) = N3.frac (62316371749504053790348475790442582323301544679776083828211995706862236743752740955650666941644000) (13910761864698939685168844098746403202706877993956613185088030893957724182487789119254626356836537837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13910761864698939685168844098746403202706877993956613185088030893957724182487789119254626356836537837 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13910761864698939685168844098746403202706877993956613185088030893957724182487789119254626356836537837 + (62316371749504053790348475790442582323301544679776083828211995706862236743752740955650666941644000 : Int) * 3) * (41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511 : Int) = (14097710979947451846539889526117730949676782627995941436572666881078310892719047342121578357661469837 : Int) * 3 * 13910761864698939685168844098746403202706877993956613185088030893957724182487789119254626356836537837 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH2)) = N3.frac (14097710979947451846539889526117730949676782627995941436572666881078310892719047342121578357661469837) (41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14097710979947451846539889526117730949676782627995941436572666881078310892719047342121578357661469837 : Int) * 41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511 = (14097710979947451846539889526117730949676782627995941436572666881078310892719047342121578357661469837 : Int) * 41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH2)) = q11EdgeS005G022082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 1 4 q11EdgeS005G022082F04LogH2 q11EdgeS005G022082F04LogH1 q11EdgeS005G022082F04LogH2_exact hBridge32
theorem q11EdgeS005G022082F04LogH0_exact : hsum (q11EdgeS005G022082F04LogY ^ 2) 0 6 = q11EdgeS005G022082F04LogH0 := by
  have hBridge1 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge8 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F04LogH0 = N3.frac (51379310369333662001467271740875063047872329080521560619775753231897352506260968711234529813644554607673077308346650026676348) (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973) := by simp only [q11EdgeS005G022082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F04LogH1 = N3.frac (14097710979947451846539889526117730949676782627995941436572666881078310892719047342121578357661469837) (41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511) := by simp only [q11EdgeS005G022082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80822700282778224755625 : Int) * (14097710979947451846539889526117730949676782627995941436572666881078310892719047342121578357661469837 : Int) * (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 : Int) = (379805023068508200128254144971806446706639765113290663457981851816929544458043039598611699271885382047288260081459211194375 : Int) * 3666190668944277720073129 * 41732285594096819055506532296239209608120633981869839555264092681873172547463367357763879070509613511 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH1) = N3.frac (379805023068508200128254144971806446706639765113290663457981851816929544458043039598611699271885382047288260081459211194375) (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 + (379805023068508200128254144971806446706639765113290663457981851816929544458043039598611699271885382047288260081459211194375 : Int) * 1) * (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 : Int) = (51379310369333662001467271740875063047872329080521560619775753231897352506260968711234529813644554607673077308346650026676348 : Int) * 1 * 50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH1)) = N3.frac (51379310369333662001467271740875063047872329080521560619775753231897352506260968711234529813644554607673077308346650026676348) (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51379310369333662001467271740875063047872329080521560619775753231897352506260968711234529813644554607673077308346650026676348 : Int) * 50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 = (51379310369333662001467271740875063047872329080521560619775753231897352506260968711234529813644554607673077308346650026676348 : Int) * 50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082F04LogY ^ 2) * q11EdgeS005G022082F04LogH1)) = q11EdgeS005G022082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 0 5 q11EdgeS005G022082F04LogH1 q11EdgeS005G022082F04LogH0 q11EdgeS005G022082F04LogH1_exact hBridge32
theorem q11EdgeS005G022082F04LogP0_exact : (q11EdgeS005G022082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082F04LogP0 := by
  have hBridge1 : q11EdgeS005G022082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082F04LogP1_exact : (q11EdgeS005G022082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082F04LogP1 := by
  have hBridge1 : q11EdgeS005G022082F04LogP1 = N3.frac (80822700282778224755625) (3666190668944277720073129) := by simp only [q11EdgeS005G022082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge10 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (80822700282778224755625 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1 * 3666190668944277720073129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F04LogP0 * (q11EdgeS005G022082F04LogY ^ 2)) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80822700282778224755625 : Int) * 3666190668944277720073129 = (80822700282778224755625 : Int) * 3666190668944277720073129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F04LogP0 * (q11EdgeS005G022082F04LogY ^ 2)) = q11EdgeS005G022082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 0 q11EdgeS005G022082F04LogP0 q11EdgeS005G022082F04LogP1 q11EdgeS005G022082F04LogP0_exact hBridge19
theorem q11EdgeS005G022082F04LogP2_exact : (q11EdgeS005G022082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082F04LogP2 := by
  have hBridge1 : q11EdgeS005G022082F04LogP2 = N3.frac (6532308880999799331876429770942767590969140625) (13440954021054090555556504047346850570777107850641) := by simp only [q11EdgeS005G022082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F04LogP1 = N3.frac (80822700282778224755625) (3666190668944277720073129) := by simp only [q11EdgeS005G022082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge10 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge9.trans hBridge8
  have hInt11 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13440954021054090555556504047346850570777107850641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (80822700282778224755625 : Int) * (80822700282778224755625 : Int) * (13440954021054090555556504047346850570777107850641 : Int) = (6532308880999799331876429770942767590969140625 : Int) * 3666190668944277720073129 * 3666190668944277720073129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F04LogP1 * (q11EdgeS005G022082F04LogY ^ 2)) = N3.frac (6532308880999799331876429770942767590969140625) (13440954021054090555556504047346850570777107850641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13440954021054090555556504047346850570777107850641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13440954021054090555556504047346850570777107850641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6532308880999799331876429770942767590969140625 : Int) * 13440954021054090555556504047346850570777107850641 = (6532308880999799331876429770942767590969140625 : Int) * 13440954021054090555556504047346850570777107850641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F04LogP1 * (q11EdgeS005G022082F04LogY ^ 2)) = q11EdgeS005G022082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 1 q11EdgeS005G022082F04LogP1 q11EdgeS005G022082F04LogP2 q11EdgeS005G022082F04LogP1_exact hBridge19
theorem q11EdgeS005G022082F04LogP3_exact : (q11EdgeS005G022082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082F04LogP3 := by
  have hBridge1 : q11EdgeS005G022082F04LogP3 = N3.frac (527958842843577190384975618077852790411671432679828285669806884765625) (49277100213697575736616902838167347283010254000682105882975743138529525689) := by simp only [q11EdgeS005G022082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F04LogP2 = N3.frac (6532308880999799331876429770942767590969140625) (13440954021054090555556504047346850570777107850641) := by simp only [q11EdgeS005G022082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge10 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge9.trans hBridge8
  have hInt11 : (13440954021054090555556504047346850570777107850641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49277100213697575736616902838167347283010254000682105882975743138529525689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6532308880999799331876429770942767590969140625 : Int) * (80822700282778224755625 : Int) * (49277100213697575736616902838167347283010254000682105882975743138529525689 : Int) = (527958842843577190384975618077852790411671432679828285669806884765625 : Int) * 13440954021054090555556504047346850570777107850641 * 3666190668944277720073129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F04LogP2 * (q11EdgeS005G022082F04LogY ^ 2)) = N3.frac (527958842843577190384975618077852790411671432679828285669806884765625) (49277100213697575736616902838167347283010254000682105882975743138529525689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49277100213697575736616902838167347283010254000682105882975743138529525689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (49277100213697575736616902838167347283010254000682105882975743138529525689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (527958842843577190384975618077852790411671432679828285669806884765625 : Int) * 49277100213697575736616902838167347283010254000682105882975743138529525689 = (527958842843577190384975618077852790411671432679828285669806884765625 : Int) * 49277100213697575736616902838167347283010254000682105882975743138529525689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F04LogP2 * (q11EdgeS005G022082F04LogY ^ 2)) = q11EdgeS005G022082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 2 q11EdgeS005G022082F04LogP2 q11EdgeS005G022082F04LogP3 q11EdgeS005G022082F04LogP2_exact hBridge19
theorem q11EdgeS005G022082F04LogP4_exact : (q11EdgeS005G022082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082F04LogP4 := by
  have hBridge1 : q11EdgeS005G022082F04LogP4 = N3.frac (42671059316788850508668537214872168771610103918186148943761730470714569343743921051025390625) (180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881) := by simp only [q11EdgeS005G022082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F04LogP3 = N3.frac (527958842843577190384975618077852790411671432679828285669806884765625) (49277100213697575736616902838167347283010254000682105882975743138529525689) := by simp only [q11EdgeS005G022082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge10 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge9.trans hBridge8
  have hInt11 : (49277100213697575736616902838167347283010254000682105882975743138529525689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (527958842843577190384975618077852790411671432679828285669806884765625 : Int) * (80822700282778224755625 : Int) * (180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881 : Int) = (42671059316788850508668537214872168771610103918186148943761730470714569343743921051025390625 : Int) * 49277100213697575736616902838167347283010254000682105882975743138529525689 * 3666190668944277720073129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F04LogP3 * (q11EdgeS005G022082F04LogY ^ 2)) = N3.frac (42671059316788850508668537214872168771610103918186148943761730470714569343743921051025390625) (180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42671059316788850508668537214872168771610103918186148943761730470714569343743921051025390625 : Int) * 180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881 = (42671059316788850508668537214872168771610103918186148943761730470714569343743921051025390625 : Int) * 180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F04LogP3 * (q11EdgeS005G022082F04LogY ^ 2)) = q11EdgeS005G022082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 3 q11EdgeS005G022082F04LogP3 q11EdgeS005G022082F04LogP4 q11EdgeS005G022082F04LogP3_exact hBridge19
theorem q11EdgeS005G022082F04LogP5_exact : (q11EdgeS005G022082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082F04LogP5 := by
  have hBridge1 : q11EdgeS005G022082F04LogP5 = N3.frac (3448790237909476630050488308847809558889333651200332994724976486211249241003919324813157804838861184024810791015625) (662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649) := by simp only [q11EdgeS005G022082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F04LogP4 = N3.frac (42671059316788850508668537214872168771610103918186148943761730470714569343743921051025390625) (180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881) := by simp only [q11EdgeS005G022082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge10 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge9.trans hBridge8
  have hInt11 : (180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42671059316788850508668537214872168771610103918186148943761730470714569343743921051025390625 : Int) * (80822700282778224755625 : Int) * (662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649 : Int) = (3448790237909476630050488308847809558889333651200332994724976486211249241003919324813157804838861184024810791015625 : Int) * 180659244996090125781413559723979262372816597324111859546597803817632781590750508042267874764110881 * 3666190668944277720073129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F04LogP4 * (q11EdgeS005G022082F04LogY ^ 2)) = N3.frac (3448790237909476630050488308847809558889333651200332994724976486211249241003919324813157804838861184024810791015625) (662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3448790237909476630050488308847809558889333651200332994724976486211249241003919324813157804838861184024810791015625 : Int) * 662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649 = (3448790237909476630050488308847809558889333651200332994724976486211249241003919324813157804838861184024810791015625 : Int) * 662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F04LogP4 * (q11EdgeS005G022082F04LogY ^ 2)) = q11EdgeS005G022082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 4 q11EdgeS005G022082F04LogP4 q11EdgeS005G022082F04LogP5 q11EdgeS005G022082F04LogP4_exact hBridge19
theorem q11EdgeS005G022082F04LogP6_exact : (q11EdgeS005G022082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082F04LogP6 := by
  have hBridge1 : q11EdgeS005G022082F04LogP6 = N3.frac (278740539736729037858152999175044250525892248616944433898376729697287772382525376999387900756680261514096213201456204285681247711181640625) (2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721) := by simp only [q11EdgeS005G022082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F04LogP5 = N3.frac (3448790237909476630050488308847809558889333651200332994724976486211249241003919324813157804838861184024810791015625) (662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649) := by simp only [q11EdgeS005G022082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge10 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge9.trans hBridge8
  have hInt11 : (662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3448790237909476630050488308847809558889333651200332994724976486211249241003919324813157804838861184024810791015625 : Int) * (80822700282778224755625 : Int) * (2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721 : Int) = (278740539736729037858152999175044250525892248616944433898376729697287772382525376999387900756680261514096213201456204285681247711181640625 : Int) * 662331238263183815601805423323418916898255705394912596835295732208836661841596437293972962524320379553581675951495984616649 * 3666190668944277720073129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F04LogP5 * (q11EdgeS005G022082F04LogY ^ 2)) = N3.frac (278740539736729037858152999175044250525892248616944433898376729697287772382525376999387900756680261514096213201456204285681247711181640625) (2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (278740539736729037858152999175044250525892248616944433898376729697287772382525376999387900756680261514096213201456204285681247711181640625 : Int) * 2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721 = (278740539736729037858152999175044250525892248616944433898376729697287772382525376999387900756680261514096213201456204285681247711181640625 : Int) * 2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F04LogP5 * (q11EdgeS005G022082F04LogY ^ 2)) = q11EdgeS005G022082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04LogY ^ 2) 5 q11EdgeS005G022082F04LogP5 q11EdgeS005G022082F04LogP6 q11EdgeS005G022082F04LogP5_exact hBridge19
def q11EdgeS005G022082F04LogPositive : QI := ⟨((1740840508751 : Rat) / 549755813888), ((3481681017581 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082F04LogPositive_exact : logPos q11EdgeS005G022082F04LogArgument q11EdgeS005G022082F04LogK = q11EdgeS005G022082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082F04LogArgument q11EdgeS005G022082F04LogK q11EdgeS005G022082F04LogDown q11EdgeS005G022082F04LogUp q11EdgeS005G022082F04LogY q11EdgeS005G022082F04LogH0 q11EdgeS005G022082F04LogP6 q11EdgeS005G022082F04LogPositive
    q11EdgeS005G022082F04LogDown_exact q11EdgeS005G022082F04LogUp_exact q11EdgeS005G022082F04LogY_exact q11EdgeS005G022082F04LogH0_exact q11EdgeS005G022082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F04LogDown = N3.frac (815218292851) (1099511627776) := by simp only [q11EdgeS005G022082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082F04LogUp = N3.frac (203804573213) (274877906944) := by simp only [q11EdgeS005G022082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082F04LogY = N3.frac (-284293334925) (1914729920627) := by simp only [q11EdgeS005G022082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082F04LogH0 = N3.frac (51379310369333662001467271740875063047872329080521560619775753231897352506260968711234529813644554607673077308346650026676348) (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973) := by simp only [q11EdgeS005G022082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082F04LogP6 = N3.frac (278740539736729037858152999175044250525892248616944433898376729697287772382525376999387900756680261514096213201456204285681247711181640625) (2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721) := by simp only [q11EdgeS005G022082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (815218292851 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1914729920627 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-284293334925 : Int) * 1 < (0 : Int) * 1914729920627 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082F04LogY) = N3.frac (284293334925) (1914729920627) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-284293334925) (1914729920627))
  have hInt18 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-284293334925 : Int) * (51379310369333662001467271740875063047872329080521560619775753231897352506260968711234529813644554607673077308346650026676348 : Int) * (97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071 : Int) = (-14606795491044500220459880926454582111649259359928533326961598791949945229283237737277943794535349197981654142127211674035659186539853900 : Int) * 1914729920627 * 50999505346265153801339017595903256601165689315408269956317771380080422961802925671635918114372669225625789048265190815481973 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0) = N3.frac (-14606795491044500220459880926454582111649259359928533326961598791949945229283237737277943794535349197981654142127211674035659186539853900) (97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-14606795491044500220459880926454582111649259359928533326961598791949945229283237737277943794535349197981654142127211674035659186539853900 : Int) * (97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071 : Int) = (-29213590982089000440919761852909164223298518719857066653923197583899890458566475474555887589070698395963308284254423348071318373079707800 : Int) * 1 * 97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0)) = N3.frac (-29213590982089000440919761852909164223298518719857066653923197583899890458566475474555887589070698395963308284254423348071318373079707800) (97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4649409623936986158866103518819040596139799429920748249714617525760896850186991691868386294824846887716497130849300612799727644331193125392557022541474302120067 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (284293334925 : Int) * (278740539736729037858152999175044250525892248616944433898376729697287772382525376999387900756680261514096213201456204285681247711181640625 : Int) * (4649409623936986158866103518819040596139799429920748249714617525760896850186991691868386294824846887716497130849300612799727644331193125392557022541474302120067 : Int) = (79244077620549179683780895236364103816453092420518351976385739029657226538052452220598875989811562517763542348355795182708399337346851825714111328125 : Int) * 1914729920627 * 2428232605470793664328343441400429601257669838852358488634359854463000829609791741126104549062866963218540787680006347278661454555153341619310924721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) = N3.frac (79244077620549179683780895236364103816453092420518351976385739029657226538052452220598875989811562517763542348355795182708399337346851825714111328125) (4649409623936986158866103518819040596139799429920748249714617525760896850186991691868386294824846887716497130849300612799727644331193125392557022541474302120067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1914729920627 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-284293334925 : Int) * (-284293334925 : Int) * (3666190668944277720073129 : Int) = (80822700282778224755625 : Int) * 1914729920627 * 1914729920627 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) = N3.frac (80822700282778224755625) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082F04LogY ^ 2) = (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogY) := pow_two q11EdgeS005G022082F04LogY
  have hBridge39 : (q11EdgeS005G022082F04LogY ^ 2) = N3.frac (80822700282778224755625) (3666190668944277720073129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3666190668944277720073129 - (80822700282778224755625 : Int) * 1) * (3666190668944277720073129 : Int) = (3585367968661499495317504 : Int) * 1 * 3666190668944277720073129 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2)) = N3.frac (3585367968661499495317504) (3666190668944277720073129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4649409623936986158866103518819040596139799429920748249714617525760896850186991691868386294824846887716497130849300612799727644331193125392557022541474302120067 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3666190668944277720073129 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4546911452276008893241490186045334570950711319426331402664610694134682777281111000047518869404730200564900770058523881383682702375041665266008392035343313928192 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3585367968661499495317504 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (79244077620549179683780895236364103816453092420518351976385739029657226538052452220598875989811562517763542348355795182708399337346851825714111328125 : Int) * 3666190668944277720073129 * (4546911452276008893241490186045334570950711319426331402664610694134682777281111000047518869404730200564900770058523881383682702375041665266008392035343313928192 : Int) = (79244077620549179683780895236364103816453092420518351976385739029657226538052452220598875989811562517763542348355795182708399337346851825714111328125 : Int) * 4649409623936986158866103518819040596139799429920748249714617525760896850186991691868386294824846887716497130849300612799727644331193125392557022541474302120067 * (3585367968661499495317504 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2))) = N3.frac (79244077620549179683780895236364103816453092420518351976385739029657226538052452220598875989811562517763542348355795182708399337346851825714111328125) (4546911452276008893241490186045334570950711319426331402664610694134682777281111000047518869404730200564900770058523881383682702375041665266008392035343313928192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4546911452276008893241490186045334570950711319426331402664610694134682777281111000047518869404730200564900770058523881383682702375041665266008392035343313928192 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2273455726138004446620745093022667285475355659713165701332305347067341388640555500023759434702365100282450385029261940691841351187520832633004196017671656964096 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (79244077620549179683780895236364103816453092420518351976385739029657226538052452220598875989811562517763542348355795182708399337346851825714111328125 : Int) * (2273455726138004446620745093022667285475355659713165701332305347067341388640555500023759434702365100282450385029261940691841351187520832633004196017671656964096 : Int) = (79244077620549179683780895236364103816453092420518351976385739029657226538052452220598875989811562517763542348355795182708399337346851825714111328125 : Int) * 1 * 4546911452276008893241490186045334570950711319426331402664610694134682777281111000047518869404730200564900770058523881383682702375041665266008392035343313928192 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2)))) = N3.frac (79244077620549179683780895236364103816453092420518351976385739029657226538052452220598875989811562517763542348355795182708399337346851825714111328125) (2273455726138004446620745093022667285475355659713165701332305347067341388640555500023759434702365100282450385029261940691841351187520832633004196017671656964096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G022082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G022082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G022082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((203804573213 : Int) * 1099511627776 - (815218292851 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082F04LogUp - q11EdgeS005G022082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (815218292851 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (815218292851 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (815218292851 : Int) = (1 : Int) * 1099511627776 * (815218292851 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082F04LogUp - q11EdgeS005G022082F04LogDown) / q11EdgeS005G022082F04LogDown) = N3.frac (1) (815218292851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2273455726138004446620745093022667285475355659713165701332305347067341388640555500023759434702365100282450385029261940691841351187520832633004196017671656964096 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-29213590982089000440919761852909164223298518719857066653923197583899890458566475474555887589070698395963308284254423348071318373079707800 : Int) * 2273455726138004446620745093022667285475355659713165701332305347067341388640555500023759434702365100282450385029261940691841351187520832633004196017671656964096 - (79244077620549179683780895236364103816453092420518351976385739029657226538052452220598875989811562517763542348355795182708399337346851825714111328125 : Int) * 97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071) * (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 : Int) = (-52370736684481963775320012052405744341739822394843888598582334652597048320421256923282974400070175518613616847358887624104281831128127056676824877166916844931225 : Int) * 97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071 * 2273455726138004446620745093022667285475355659713165701332305347067341388640555500023759434702365100282450385029261940691841351187520832633004196017671656964096 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2))))) = N3.frac (-52370736684481963775320012052405744341739822394843888598582334652597048320421256923282974400070175518613616847358887624104281831128127056676824877166916844931225) (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-52370736684481963775320012052405744341739822394843888598582334652597048320421256923282974400070175518613616847358887624104281831128127056676824877166916844931225 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392) * (16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000 : Int) = (52864784488218316963929913557575409792269385314969105394461109992075916920525143293168075827867767751946753867605108291771919864708990285814717816624971466199425872903962113207 : Int) * 175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2))))) + ((q11EdgeS005G022082F04LogK : Rat) * L2.lo)) = N3.frac (52864784488218316963929913557575409792269385314969105394461109992075916920525143293168075827867767751946753867605108291771919864708990285814717816624971466199425872903962113207) (16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2273455726138004446620745093022667285475355659713165701332305347067341388640555500023759434702365100282450385029261940691841351187520832633004196017671656964096 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-29213590982089000440919761852909164223298518719857066653923197583899890458566475474555887589070698395963308284254423348071318373079707800 : Int) * 2273455726138004446620745093022667285475355659713165701332305347067341388640555500023759434702365100282450385029261940691841351187520832633004196017671656964096 + (79244077620549179683780895236364103816453092420518351976385739029657226538052452220598875989811562517763542348355795182708399337346851825714111328125 : Int) * 97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071) * (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 : Int) = (-52370736672278375821755438381103486475339750407110112365822508448233644509854044036422896758097948616182636219623302102457489372991033558725409696006943700399975 : Int) * 97650278823670540088933804487721998872320794098567418701559715151770920506529504124067822156375052454280592618789054682174807565039357071 * 2273455726138004446620745093022667285475355659713165701332305347067341388640555500023759434702365100282450385029261940691841351187520832633004196017671656964096 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2))))) = N3.frac (-52370736672278375821755438381103486475339750407110112365822508448233644509854044036422896758097948616182636219623302102457489372991033558725409696006943700399975) (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (815218292851 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-52370736672278375821755438381103486475339750407110112365822508448233644509854044036422896758097948616182636219623302102457489372991033558725409696006943700399975 : Int) * 815218292851 + (1 : Int) * 175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392) * (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 : Int) = (-52370736672063640587711049865078845132986534909537572620402170853981183576340862965032504451065900783787077794944175226038828004679892964730177731041664289191783 : Int) * 175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 * 815218292851 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2))))) + ((q11EdgeS005G022082F04LogUp - q11EdgeS005G022082F04LogDown) / q11EdgeS005G022082F04LogDown)) = N3.frac (-52370736672063640587711049865078845132986534909537572620402170853981183576340862965032504451065900783787077794944175226038828004679892964730177731041664289191783) (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-52370736672063640587711049865078845132986534909537572620402170853981183576340862965032504451065900783787077794944175226038828004679892964730177731041664289191783 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392) * (16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000 : Int) = (52864784489402620551698872854935832968148126993790673204814215129672565474286943250145099561353074358462226893382459953613712660337013427591089397352782142421573682453942618953 : Int) * 175056090912626342389797372162745380981602385797913759002587511724185286925322773501829476472082112721748679647253169433271784041439104112741323093360717586235392 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2))))) + ((q11EdgeS005G022082F04LogUp - q11EdgeS005G022082F04LogDown) / q11EdgeS005G022082F04LogDown)) + ((q11EdgeS005G022082F04LogK : Rat) * L2.hi)) = N3.frac (52864784489402620551698872854935832968148126993790673204814215129672565474286943250145099561353074358462226893382459953613712660337013427591089397352782142421573682453942618953) (16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3481681017502 : Int) * 16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000 ≤ (52864784488218316963929913557575409792269385314969105394461109992075916920525143293168075827867767751946753867605108291771919864708990285814717816624971466199425872903962113207 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (52864784488218316963929913557575409792269385314969105394461109992075916920525143293168075827867767751946753867605108291771919864708990285814717816624971466199425872903962113207 : Int) * 1099511627776 < ((3481681017502 : Int)+1) * 16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2))))) + ((q11EdgeS005G022082F04LogK : Rat) * L2.lo))) = N3.frac (3481681017502) 1099511627776 := root129_rdn_cert (3481681017502 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3481681017581 : Int)-1) * 16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000 < (52864784489402620551698872854935832968148126993790673204814215129672565474286943250145099561353074358462226893382459953613712660337013427591089397352782142421573682453942618953 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (52864784489402620551698872854935832968148126993790673204814215129672565474286943250145099561353074358462226893382459953613712660337013427591089397352782142421573682453942618953 : Int) * 1099511627776 ≤ (3481681017581 : Int) * 16694649783384927977542626587175882433090437488356948757418395206850556080372121191199252745826922676253192867970768874480417637008581553720600423179694899200000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2))))) + ((q11EdgeS005G022082F04LogUp - q11EdgeS005G022082F04LogDown) / q11EdgeS005G022082F04LogDown)) + ((q11EdgeS005G022082F04LogK : Rat) * L2.hi))) = N3.frac (3481681017581) 1099511627776 := root129_rup_cert (3481681017581 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082F04LogPositive.lo = N3.frac (1740840508751) (549755813888) := by simp only [q11EdgeS005G022082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082F04LogPositive.hi = N3.frac (3481681017581) (1099511627776) := by simp only [q11EdgeS005G022082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3481681017502 : Int) * 549755813888 = (1740840508751 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2))))) + ((q11EdgeS005G022082F04LogK : Rat) * L2.lo))) = q11EdgeS005G022082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3481681017581 : Int) * 1099511627776 = (3481681017581 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082F04LogY * q11EdgeS005G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F04LogY) * q11EdgeS005G022082F04LogP6) / ((1 : Rat) - (q11EdgeS005G022082F04LogY ^ 2))))) + ((q11EdgeS005G022082F04LogUp - q11EdgeS005G022082F04LogDown) / q11EdgeS005G022082F04LogDown)) + ((q11EdgeS005G022082F04LogK : Rat) * L2.hi))) = q11EdgeS005G022082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082F04LogValue : QI := ⟨((1740840508751 : Rat) / 549755813888), ((3481681017581 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082F04LogValue_exact : logI q11EdgeS005G022082F04LogArgument = q11EdgeS005G022082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082F04LogArgument q11EdgeS005G022082F04LogK q11EdgeS005G022082F04LogPositive q11EdgeS005G022082F04LogValue q11EdgeS005G022082F04LogK_exact q11EdgeS005G022082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F04LogArgument = N3.frac (77047386345421481058682086584948040435744361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (77047386345421481058682086584948040435744361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F04LogPositive.lo = N3.frac (1740840508751) (549755813888) := by simp only [q11EdgeS005G022082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082F04LogPositive.hi = N3.frac (3481681017581) (1099511627776) := by simp only [q11EdgeS005G022082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082F04LogValue.lo = N3.frac (1740840508751) (549755813888) := by simp only [q11EdgeS005G022082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082F04LogValue.hi = N3.frac (3481681017581) (1099511627776) := by simp only [q11EdgeS005G022082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1740840508751 : Int) * 549755813888 = (1740840508751 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082F04LogPositive.lo = q11EdgeS005G022082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3481681017581 : Int) * 1099511627776 = (3481681017581 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082F04LogPositive.hi = q11EdgeS005G022082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082F04AtanMagnitude : Rat := ((8637496116320108111981 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082F04AtanReduced : Rat := ((1562385095287500000000 : Rat) / 8637496116320108111981)
def q11EdgeS005G022082F04AtanRatio : Rat := ((-2387955735170108111981 : Rat) / 36112369560567932447924)
def q11EdgeS005G022082F04AtanDown : Rat := ((-36352988317 : Rat) / 549755813888)
def q11EdgeS005G022082F04AtanUp : Rat := ((-72705976633 : Rat) / 1099511627776)
def q11EdgeS005G022082F04AtanIndex : Nat := 1
theorem q11EdgeS005G022082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082F04AtanArgument = q11EdgeS005G022082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082F04AtanArgument = N3.frac (8637496116320108111981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1562385095287500000000 ≤ (8637496116320108111981 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G022082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082F04AtanMagnitude = N3.frac (8637496116320108111981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8637496116320108111981 : Int) * 1562385095287500000000 = (8637496116320108111981 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082F04AtanArgument = q11EdgeS005G022082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082F04AtanMagnitude = q11EdgeS005G022082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G022082F04AtanMagnitude = N3.frac (8637496116320108111981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1562385095287500000000 < (8637496116320108111981 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8637496116320108111981 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8637496116320108111981 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1562385095287500000000 * (8637496116320108111981 : Int) = (1562385095287500000000 : Int) * 1 * (8637496116320108111981 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G022082F04AtanMagnitude) = N3.frac (1562385095287500000000) (8637496116320108111981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G022082F04AtanReduced = N3.frac (1562385095287500000000) (8637496116320108111981) := by simp only [q11EdgeS005G022082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (8637496116320108111981 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8637496116320108111981 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1562385095287500000000 : Int) * 8637496116320108111981 = (1562385095287500000000 : Int) * 8637496116320108111981 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G022082F04AtanMagnitude) = q11EdgeS005G022082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G022082F04AtanIndex_exact : atIdx q11EdgeS005G022082F04AtanReduced = q11EdgeS005G022082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G022082F04AtanReduced = N3.frac (1562385095287500000000) (8637496116320108111981) := by simp only [q11EdgeS005G022082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (8637496116320108111981 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 8637496116320108111981 ≤ (1562385095287500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8637496116320108111981 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1562385095287500000000 : Int) * 8 < (3 : Int) * 8637496116320108111981 := by decide +kernel
  have hBridge25 : q11EdgeS005G022082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G022082F04AtanIndex]
theorem q11EdgeS005G022082F04AtanRatio_exact : (q11EdgeS005G022082F04AtanReduced - (q11EdgeS005G022082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082F04AtanReduced * ((q11EdgeS005G022082F04AtanIndex : Rat) / 4)) = q11EdgeS005G022082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G022082F04AtanReduced = N3.frac (1562385095287500000000) (8637496116320108111981) := by simp only [q11EdgeS005G022082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G022082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G022082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G022082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8637496116320108111981 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34549984465280432447924 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1562385095287500000000 : Int) * 4 - (1 : Int) * 8637496116320108111981) * (34549984465280432447924 : Int) = (-2387955735170108111981 : Int) * 8637496116320108111981 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082F04AtanReduced - ((q11EdgeS005G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2387955735170108111981) (34549984465280432447924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8637496116320108111981 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8637496116320108111981 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1562385095287500000000 : Int) * (1 : Int) * (8637496116320108111981 : Int) = (390596273821875000000 : Int) * 8637496116320108111981 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F04AtanReduced * ((q11EdgeS005G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (390596273821875000000) (8637496116320108111981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8637496116320108111981 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8637496116320108111981 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8637496116320108111981 + (390596273821875000000 : Int) * 1) * (8637496116320108111981 : Int) = (9028092390141983111981 : Int) * 1 * 8637496116320108111981 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082F04AtanReduced * ((q11EdgeS005G022082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9028092390141983111981) (8637496116320108111981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34549984465280432447924 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8637496116320108111981 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (36112369560567932447924 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9028092390141983111981 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2387955735170108111981 : Int) * 8637496116320108111981 * (36112369560567932447924 : Int) = (-2387955735170108111981 : Int) * 34549984465280432447924 * (9028092390141983111981 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082F04AtanReduced - ((q11EdgeS005G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082F04AtanReduced * ((q11EdgeS005G022082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2387955735170108111981) (36112369560567932447924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082F04AtanRatio = N3.frac (-2387955735170108111981) (36112369560567932447924) := by simp only [q11EdgeS005G022082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (36112369560567932447924 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (36112369560567932447924 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2387955735170108111981 : Int) * 36112369560567932447924 = (-2387955735170108111981 : Int) * 36112369560567932447924 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082F04AtanReduced - ((q11EdgeS005G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082F04AtanReduced * ((q11EdgeS005G022082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082F04AtanDown_exact : rdn q11EdgeS005G022082F04AtanRatio = q11EdgeS005G022082F04AtanDown := by
  have hBridge1 : q11EdgeS005G022082F04AtanRatio = N3.frac (-2387955735170108111981) (36112369560567932447924) := by simp only [q11EdgeS005G022082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (36112369560567932447924 : Nat) := by decide +kernel
  have hInt3 : (-72705976634 : Int) * 36112369560567932447924 ≤ (-2387955735170108111981 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2387955735170108111981 : Int) * 1099511627776 < ((-72705976634 : Int)+1) * 36112369560567932447924 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082F04AtanRatio) = N3.frac (-72705976634) 1099511627776 := root129_rdn_cert (-72705976634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-72705976634 : Int) * 549755813888 = (-36352988317 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082F04AtanRatio) = q11EdgeS005G022082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082F04AtanUp_exact : rup q11EdgeS005G022082F04AtanRatio = q11EdgeS005G022082F04AtanUp := by
  have hBridge1 : q11EdgeS005G022082F04AtanRatio = N3.frac (-2387955735170108111981) (36112369560567932447924) := by simp only [q11EdgeS005G022082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (36112369560567932447924 : Nat) := by decide +kernel
  have hInt3 : ((-72705976633 : Int)-1) * 36112369560567932447924 < (-2387955735170108111981 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2387955735170108111981 : Int) * 1099511627776 ≤ (-72705976633 : Int) * 36112369560567932447924 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082F04AtanRatio) = N3.frac (-72705976633) 1099511627776 := root129_rup_cert (-72705976633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082F04AtanUp = N3.frac (-72705976633) (1099511627776) := by simp only [q11EdgeS005G022082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-72705976633 : Int) * 1099511627776 = (-72705976633 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082F04AtanRatio) = q11EdgeS005G022082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082F04AtanH0 : Rat := ((8725086560230158348655423017321853810143332688134974611064563119914759467288236363050278137037573340370166202601659274317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G022082F04AtanH1 : Rat := ((9611768234924193568814919658256527385281926307235244139183986705738071525605352579027737385077787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G022082F04AtanH2 : Rat := ((19072089669998052943627685454837254891474851280678936486743813215076239037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G022082F04AtanH3 : Rat := ((9012396770339914395772073349876154050353435955055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G022082F04AtanH4 : Rat := ((3312652146104046784009583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G022082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082F04AtanP1 : Rat := ((1321539759575938492489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G022082F04AtanP2 : Rat := ((1746467336140029314457177887432501909415121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G022082F04AtanP3 : Rat := ((2308026023509724095238442192754412867968679725745997824441526169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G022082F04AtanP4 : Rat := ((3050148156204050143583475711192046187217575930090736457040786750906379531104303444641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G022082F04AtanP5 : Rat := ((4030892061020892512527485420122721318407278401449663648191545984015073468401658759610836192845947405801449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G022082F04AtanP6 : Rat := ((5326984125198109481980728594983382381595523903997444237318365499308241088946785737220175318439377496005937148821057869911816561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G022082F04AtanH6_exact : hsum (-q11EdgeS005G022082F04AtanDown ^ 2) 6 0 = q11EdgeS005G022082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge8 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (-1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082F04AtanH5_exact : hsum (-q11EdgeS005G022082F04AtanDown ^ 2) 5 1 = q11EdgeS005G022082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge8 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (-1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1321539759575938492489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH6)) = q11EdgeS005G022082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F04AtanDown ^ 2) 5 0 q11EdgeS005G022082F04AtanH6 q11EdgeS005G022082F04AtanH5 q11EdgeS005G022082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_341a8775be55486f : q11EdgeS005G022082F04AtanH4 = N3.frac (3312652146104046784009583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanH4_exact : hsum (-q11EdgeS005G022082F04AtanDown ^ 2) 4 2 = q11EdgeS005G022082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge8 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (-1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F04AtanH4 = N3.frac (3312652146104046784009583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_341a8775be55486f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1321539759575938492489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1321539759575938492489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH5) = N3.frac (-1321539759575938492489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1321539759575938492489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312652146104046784009583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH5)) = N3.frac (3312652146104046784009583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312652146104046784009583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312652146104046784009583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH5)) = q11EdgeS005G022082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F04AtanDown ^ 2) 4 1 q11EdgeS005G022082F04AtanH5 q11EdgeS005G022082F04AtanH4 q11EdgeS005G022082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33786f3d872d1fa3 : q11EdgeS005G022082F04AtanH3 = N3.frac (9012396770339914395772073349876154050353435955055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanH3_exact : hsum (-q11EdgeS005G022082F04AtanDown ^ 2) 3 3 = q11EdgeS005G022082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge8 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (-1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F04AtanH3 = N3.frac (9012396770339914395772073349876154050353435955055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33786f3d872d1fa3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F04AtanH4 = N3.frac (3312652146104046784009583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_341a8775be55486f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1321539759575938492489 : Int) * (3312652146104046784009583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4377801520721058659032364650835304823949522087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH4) = N3.frac (-4377801520721058659032364650835304823949522087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4377801520721058659032364650835304823949522087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9012396770339914395772073349876154050353435955055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH4)) = N3.frac (9012396770339914395772073349876154050353435955055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9012396770339914395772073349876154050353435955055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9012396770339914395772073349876154050353435955055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH4)) = q11EdgeS005G022082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F04AtanDown ^ 2) 3 2 q11EdgeS005G022082F04AtanH4 q11EdgeS005G022082F04AtanH3 q11EdgeS005G022082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b5f91692305b1803 : q11EdgeS005G022082F04AtanH2 = N3.frac (19072089669998052943627685454837254891474851280678936486743813215076239037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanH2_exact : hsum (-q11EdgeS005G022082F04AtanDown ^ 2) 2 4 = q11EdgeS005G022082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge8 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (-1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F04AtanH2 = N3.frac (19072089669998052943627685454837254891474851280678936486743813215076239037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b5f91692305b1803
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F04AtanH3 = N3.frac (9012396770339914395772073349876154050353435955055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33786f3d872d1fa3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1321539759575938492489 : Int) * (9012396770339914395772073349876154050353435955055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11910240661077975028291559078931932543924558035475008833340786659081895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH3) = N3.frac (-11910240661077975028291559078931932543924558035475008833340786659081895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11910240661077975028291559078931932543924558035475008833340786659081895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19072089669998052943627685454837254891474851280678936486743813215076239037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH3)) = N3.frac (19072089669998052943627685454837254891474851280678936486743813215076239037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19072089669998052943627685454837254891474851280678936486743813215076239037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19072089669998052943627685454837254891474851280678936486743813215076239037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH3)) = q11EdgeS005G022082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F04AtanDown ^ 2) 2 3 q11EdgeS005G022082F04AtanH3 q11EdgeS005G022082F04AtanH2 q11EdgeS005G022082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_672c0037f6369784 : q11EdgeS005G022082F04AtanH1 = N3.frac (9611768234924193568814919658256527385281926307235244139183986705738071525605352579027737385077787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanH1_exact : hsum (-q11EdgeS005G022082F04AtanDown ^ 2) 1 5 = q11EdgeS005G022082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge8 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (-1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F04AtanH1 = N3.frac (9611768234924193568814919658256527385281926307235244139183986705738071525605352579027737385077787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_672c0037f6369784
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F04AtanH2 = N3.frac (19072089669998052943627685454837254891474851280678936486743813215076239037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b5f91692305b1803
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1321539759575938492489 : Int) * (19072089669998052943627685454837254891474851280678936486743813215076239037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-25204524797099966990744680125631569273244486991060350225517423303583877819021777521173593093093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH2) = N3.frac (-25204524797099966990744680125631569273244486991060350225517423303583877819021777521173593093093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-25204524797099966990744680125631569273244486991060350225517423303583877819021777521173593093093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9611768234924193568814919658256527385281926307235244139183986705738071525605352579027737385077787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH2)) = N3.frac (9611768234924193568814919658256527385281926307235244139183986705738071525605352579027737385077787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9611768234924193568814919658256527385281926307235244139183986705738071525605352579027737385077787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9611768234924193568814919658256527385281926307235244139183986705738071525605352579027737385077787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH2)) = q11EdgeS005G022082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F04AtanDown ^ 2) 1 4 q11EdgeS005G022082F04AtanH2 q11EdgeS005G022082F04AtanH1 q11EdgeS005G022082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2dcd03c2b67a2317 : q11EdgeS005G022082F04AtanH0 = N3.frac (8725086560230158348655423017321853810143332688134974611064563119914759467288236363050278137037573340370166202601659274317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanH0_exact : hsum (-q11EdgeS005G022082F04AtanDown ^ 2) 0 6 = q11EdgeS005G022082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge8 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (-1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F04AtanH0 = N3.frac (8725086560230158348655423017321853810143332688134974611064563119914759467288236363050278137037573340370166202601659274317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2dcd03c2b67a2317
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F04AtanH1 = N3.frac (9611768234924193568814919658256527385281926307235244139183986705738071525605352579027737385077787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_672c0037f6369784
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1321539759575938492489 : Int) * (9611768234924193568814919658256527385281926307235244139183986705738071525605352579027737385077787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12702333882281361459576915285993987271150292483442842019650425410771792758985062136949547645705552135111620528780241843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH1) = N3.frac (-12702333882281361459576915285993987271150292483442842019650425410771792758985062136949547645705552135111620528780241843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12702333882281361459576915285993987271150292483442842019650425410771792758985062136949547645705552135111620528780241843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8725086560230158348655423017321853810143332688134974611064563119914759467288236363050278137037573340370166202601659274317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH1)) = N3.frac (8725086560230158348655423017321853810143332688134974611064563119914759467288236363050278137037573340370166202601659274317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8725086560230158348655423017321853810143332688134974611064563119914759467288236363050278137037573340370166202601659274317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8725086560230158348655423017321853810143332688134974611064563119914759467288236363050278137037573340370166202601659274317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082F04AtanDown ^ 2)) * q11EdgeS005G022082F04AtanH1)) = q11EdgeS005G022082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F04AtanDown ^ 2) 0 5 q11EdgeS005G022082F04AtanH1 q11EdgeS005G022082F04AtanH0 q11EdgeS005G022082F04AtanH1_exact hBridge33
theorem q11EdgeS005G022082F04AtanP0_exact : (q11EdgeS005G022082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G022082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f020137840861d13 : q11EdgeS005G022082F04AtanP1 = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanP1_exact : (q11EdgeS005G022082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G022082F04AtanP1 = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f020137840861d13
  have hBridge2 : q11EdgeS005G022082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge10 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1321539759575938492489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F04AtanP0 * (q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1321539759575938492489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1321539759575938492489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F04AtanP0 * (q11EdgeS005G022082F04AtanDown ^ 2)) = q11EdgeS005G022082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04AtanDown ^ 2) 0 q11EdgeS005G022082F04AtanP0 q11EdgeS005G022082F04AtanP1 q11EdgeS005G022082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_09289cff8eeb817b : q11EdgeS005G022082F04AtanP2 = N3.frac (1746467336140029314457177887432501909415121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanP2_exact : (q11EdgeS005G022082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G022082F04AtanP2 = N3.frac (1746467336140029314457177887432501909415121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_09289cff8eeb817b
  have hBridge2 : q11EdgeS005G022082F04AtanP1 = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f020137840861d13
  have hBridge3 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge10 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1321539759575938492489 : Int) * (1321539759575938492489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1746467336140029314457177887432501909415121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F04AtanP1 * (q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (1746467336140029314457177887432501909415121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1746467336140029314457177887432501909415121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1746467336140029314457177887432501909415121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F04AtanP1 * (q11EdgeS005G022082F04AtanDown ^ 2)) = q11EdgeS005G022082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04AtanDown ^ 2) 1 q11EdgeS005G022082F04AtanP1 q11EdgeS005G022082F04AtanP2 q11EdgeS005G022082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cee823db0c84d29b : q11EdgeS005G022082F04AtanP3 = N3.frac (2308026023509724095238442192754412867968679725745997824441526169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanP3_exact : (q11EdgeS005G022082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G022082F04AtanP3 = N3.frac (2308026023509724095238442192754412867968679725745997824441526169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cee823db0c84d29b
  have hBridge2 : q11EdgeS005G022082F04AtanP2 = N3.frac (1746467336140029314457177887432501909415121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_09289cff8eeb817b
  have hBridge3 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge10 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1746467336140029314457177887432501909415121 : Int) * (1321539759575938492489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2308026023509724095238442192754412867968679725745997824441526169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F04AtanP2 * (q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (2308026023509724095238442192754412867968679725745997824441526169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2308026023509724095238442192754412867968679725745997824441526169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2308026023509724095238442192754412867968679725745997824441526169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F04AtanP2 * (q11EdgeS005G022082F04AtanDown ^ 2)) = q11EdgeS005G022082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04AtanDown ^ 2) 2 q11EdgeS005G022082F04AtanP2 q11EdgeS005G022082F04AtanP3 q11EdgeS005G022082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c8324fa8e5cce7df : q11EdgeS005G022082F04AtanP4 = N3.frac (3050148156204050143583475711192046187217575930090736457040786750906379531104303444641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanP4_exact : (q11EdgeS005G022082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G022082F04AtanP4 = N3.frac (3050148156204050143583475711192046187217575930090736457040786750906379531104303444641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8324fa8e5cce7df
  have hBridge2 : q11EdgeS005G022082F04AtanP3 = N3.frac (2308026023509724095238442192754412867968679725745997824441526169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cee823db0c84d29b
  have hBridge3 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge10 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2308026023509724095238442192754412867968679725745997824441526169 : Int) * (1321539759575938492489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3050148156204050143583475711192046187217575930090736457040786750906379531104303444641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F04AtanP3 * (q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (3050148156204050143583475711192046187217575930090736457040786750906379531104303444641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3050148156204050143583475711192046187217575930090736457040786750906379531104303444641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3050148156204050143583475711192046187217575930090736457040786750906379531104303444641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F04AtanP3 * (q11EdgeS005G022082F04AtanDown ^ 2)) = q11EdgeS005G022082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04AtanDown ^ 2) 3 q11EdgeS005G022082F04AtanP3 q11EdgeS005G022082F04AtanP4 q11EdgeS005G022082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f95be934449552e : q11EdgeS005G022082F04AtanP5 = N3.frac (4030892061020892512527485420122721318407278401449663648191545984015073468401658759610836192845947405801449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanP5_exact : (q11EdgeS005G022082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G022082F04AtanP5 = N3.frac (4030892061020892512527485420122721318407278401449663648191545984015073468401658759610836192845947405801449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f95be934449552e
  have hBridge2 : q11EdgeS005G022082F04AtanP4 = N3.frac (3050148156204050143583475711192046187217575930090736457040786750906379531104303444641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8324fa8e5cce7df
  have hBridge3 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge10 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3050148156204050143583475711192046187217575930090736457040786750906379531104303444641 : Int) * (1321539759575938492489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4030892061020892512527485420122721318407278401449663648191545984015073468401658759610836192845947405801449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F04AtanP4 * (q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (4030892061020892512527485420122721318407278401449663648191545984015073468401658759610836192845947405801449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4030892061020892512527485420122721318407278401449663648191545984015073468401658759610836192845947405801449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4030892061020892512527485420122721318407278401449663648191545984015073468401658759610836192845947405801449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F04AtanP4 * (q11EdgeS005G022082F04AtanDown ^ 2)) = q11EdgeS005G022082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04AtanDown ^ 2) 4 q11EdgeS005G022082F04AtanP4 q11EdgeS005G022082F04AtanP5 q11EdgeS005G022082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b5f64d829daeaa4d : q11EdgeS005G022082F04AtanP6 = N3.frac (5326984125198109481980728594983382381595523903997444237318365499308241088946785737220175318439377496005937148821057869911816561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanP6_exact : (q11EdgeS005G022082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G022082F04AtanP6 = N3.frac (5326984125198109481980728594983382381595523903997444237318365499308241088946785737220175318439377496005937148821057869911816561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b5f64d829daeaa4d
  have hBridge2 : q11EdgeS005G022082F04AtanP5 = N3.frac (4030892061020892512527485420122721318407278401449663648191545984015073468401658759610836192845947405801449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f95be934449552e
  have hBridge3 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36352988317 : Int) * (-36352988317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1321539759575938492489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F04AtanDown ^ 2) = (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanDown) := pow_two q11EdgeS005G022082F04AtanDown
  have hBridge10 : (q11EdgeS005G022082F04AtanDown ^ 2) = N3.frac (1321539759575938492489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4030892061020892512527485420122721318407278401449663648191545984015073468401658759610836192845947405801449 : Int) * (1321539759575938492489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5326984125198109481980728594983382381595523903997444237318365499308241088946785737220175318439377496005937148821057869911816561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F04AtanP5 * (q11EdgeS005G022082F04AtanDown ^ 2)) = N3.frac (5326984125198109481980728594983382381595523903997444237318365499308241088946785737220175318439377496005937148821057869911816561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5326984125198109481980728594983382381595523903997444237318365499308241088946785737220175318439377496005937148821057869911816561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5326984125198109481980728594983382381595523903997444237318365499308241088946785737220175318439377496005937148821057869911816561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F04AtanP5 * (q11EdgeS005G022082F04AtanDown ^ 2)) = q11EdgeS005G022082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F04AtanDown ^ 2) 5 q11EdgeS005G022082F04AtanP5 q11EdgeS005G022082F04AtanP6 q11EdgeS005G022082F04AtanP5_exact hBridge19
def q11EdgeS005G022082F04AtanSeries : QI := ⟨((-1246214715589352430503125163209944314510948028010017703959539373089559026624146376666130500902697973128169164861021243806820702630921567022634856725079183413 : Rat) / (45045 * 2 ^ 507)), ((-1246214715572185663270502863956563874408596079405173819306006894631249438169407167505409714429022965543760244939214703175450150435422479141029468849006391243 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G022082F04AtanShifted : QI := ⟨((322094995099892381451069191376208875828939463323767110986015163575170084386677762852857128203439092051840461446284232517632053163019293864382274295245871377880495759939547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((322094995101529531955216670292009633999949141769354772808267602172381551265183619675609958257683270853142078749833479395077192572203723928740947090949454189016962642880549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G022082F04AtanPositive : QI := ⟨((2505221042308199097191874226664215763574444512275069855840143326376521909939003593777589009967400634357633900986232572168671490955595604123884025074408815359748286347859931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2505221042309836247705021332040751489429459569742483640941912283587259368848898297016106631700053539069867946348181498779933872227971314913255526930238704782828551053387813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G022082F04AtanValue : QI := ⟨((1530352219719 : Rat) / 1099511627776), ((1530352219721 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e6d2d054a5bdb08a : q11EdgeS005G022082F04AtanSeries.lo = N3.frac (-1246214715589352430503125163209944314510948028010017703959539373089559026624146376666130500902697973128169164861021243806820702630921567022634856725079183413) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92bfbcacbd1e851a : q11EdgeS005G022082F04AtanSeries.hi = N3.frac (-1246214715572185663270502863956563874408596079405173819306006894631249438169407167505409714429022965543760244939214703175450150435422479141029468849006391243) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanSeries_exact : atser q11EdgeS005G022082F04AtanRatio = q11EdgeS005G022082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082F04AtanRatio q11EdgeS005G022082F04AtanDown q11EdgeS005G022082F04AtanUp q11EdgeS005G022082F04AtanH0 q11EdgeS005G022082F04AtanP6 q11EdgeS005G022082F04AtanSeries
    q11EdgeS005G022082F04AtanDown_exact q11EdgeS005G022082F04AtanUp_exact q11EdgeS005G022082F04AtanH0_exact q11EdgeS005G022082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F04AtanDown = N3.frac (-36352988317) (549755813888) := by simp only [q11EdgeS005G022082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082F04AtanUp = N3.frac (-72705976633) (1099511627776) := by simp only [q11EdgeS005G022082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082F04AtanH0 = N3.frac (8725086560230158348655423017321853810143332688134974611064563119914759467288236363050278137037573340370166202601659274317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2dcd03c2b67a2317
  have hBridge7 : q11EdgeS005G022082F04AtanP6 = N3.frac (5326984125198109481980728594983382381595523903997444237318365499308241088946785737220175318439377496005937148821057869911816561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b5f64d829daeaa4d
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-36352988317 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-36352988317 : Int) * (8725086560230158348655423017321853810143332688134974611064563119914759467288236363050278137037573340370166202601659274317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-317182969788860663279730605607394240188922509307214936555121682030970320950194400177501331599327428632507316418526374604060599154489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanH0) = N3.frac (-317182969788860663279730605607394240188922509307214936555121682030970320950194400177501331599327428632507316418526374604060599154489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G022082F04AtanDown) = N3.frac (36352988317) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-36352988317) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (36352988317 : Int) * (5326984125198109481980728594983382381595523903997444237318365499308241088946785737220175318439377496005937148821057869911816561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (193651791668171339308932348632578724527285716301513319957093516405888359888301859739867265407918444785056547333728207068485173262280117837 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G022082F04AtanDown) * q11EdgeS005G022082F04AtanP6) = N3.frac (193651791668171339308932348632578724527285716301513319957093516405888359888301859739867265407918444785056547333728207068485173262280117837) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (193651791668171339308932348632578724527285716301513319957093516405888359888301859739867265407918444785056547333728207068485173262280117837 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (193651791668171339308932348632578724527285716301513319957093516405888359888301859739867265407918444785056547333728207068485173262280117837 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G022082F04AtanDown) * q11EdgeS005G022082F04AtanP6) / (13 : Rat)) = N3.frac (193651791668171339308932348632578724527285716301513319957093516405888359888301859739867265407918444785056547333728207068485173262280117837) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-317182969788860663279730605607394240188922509307214936555121682030970320950194400177501331599327428632507316418526374604060599154489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (193651791668171339308932348632578724527285716301513319957093516405888359888301859739867265407918444785056547333728207068485173262280117837 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1246214715589352430503125163209944314510948028010017703959539373089559026624146376666130500902697973128169164861021243806820702630921567022634856725079183413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanH0) - (((-q11EdgeS005G022082F04AtanDown) * q11EdgeS005G022082F04AtanP6) / (13 : Rat))) = N3.frac (-1246214715589352430503125163209944314510948028010017703959539373089559026624146376666130500902697973128169164861021243806820702630921567022634856725079183413) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-317182969788860663279730605607394240188922509307214936555121682030970320950194400177501331599327428632507316418526374604060599154489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (193651791668171339308932348632578724527285716301513319957093516405888359888301859739867265407918444785056547333728207068485173262280117837 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1246214715589351088496208902782562903609772004239456729869525403602251723966077683859796474970809975848019887986198883364947679894446582420384149123862573003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanH0) + (((-q11EdgeS005G022082F04AtanDown) * q11EdgeS005G022082F04AtanP6) / (13 : Rat))) = N3.frac (-1246214715589351088496208902782562903609772004239456729869525403602251723966077683859796474970809975848019887986198883364947679894446582420384149123862573003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-72705976633 : Int) * 549755813888 - (-36352988317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G022082F04AtanUp - q11EdgeS005G022082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1246214715589351088496208902782562903609772004239456729869525403602251723966077683859796474970809975848019887986198883364947679894446582420384149123862573003 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1246214715572185663270502863956563874408596079405173819306006894631249438169407167505409714429022965543760244939214703175450150435422479141029468849006391243 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanH0) + (((-q11EdgeS005G022082F04AtanDown) * q11EdgeS005G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G022082F04AtanUp - q11EdgeS005G022082F04AtanDown)) = N3.frac (-1246214715572185663270502863956563874408596079405173819306006894631249438169407167505409714429022965543760244939214703175450150435422479141029468849006391243) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G022082F04AtanSeries.lo = N3.frac (-1246214715589352430503125163209944314510948028010017703959539373089559026624146376666130500902697973128169164861021243806820702630921567022634856725079183413) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6d2d054a5bdb08a
  have hBridge53 : q11EdgeS005G022082F04AtanSeries.hi = N3.frac (-1246214715572185663270502863956563874408596079405173819306006894631249438169407167505409714429022965543760244939214703175450150435422479141029468849006391243) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92bfbcacbd1e851a
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1246214715589352430503125163209944314510948028010017703959539373089559026624146376666130500902697973128169164861021243806820702630921567022634856725079183413 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1246214715589352430503125163209944314510948028010017703959539373089559026624146376666130500902697973128169164861021243806820702630921567022634856725079183413 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanH0) - (((-q11EdgeS005G022082F04AtanDown) * q11EdgeS005G022082F04AtanP6) / (13 : Rat))) = q11EdgeS005G022082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1246214715572185663270502863956563874408596079405173819306006894631249438169407167505409714429022965543760244939214703175450150435422479141029468849006391243 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1246214715572185663270502863956563874408596079405173819306006894631249438169407167505409714429022965543760244939214703175450150435422479141029468849006391243 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G022082F04AtanDown * q11EdgeS005G022082F04AtanH0) + (((-q11EdgeS005G022082F04AtanDown) * q11EdgeS005G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G022082F04AtanUp - q11EdgeS005G022082F04AtanDown)) = q11EdgeS005G022082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7c7bb7b1752314d1 : q11EdgeS005G022082F04AtanShifted.lo = N3.frac (322094995099892381451069191376208875828939463323767110986015163575170084386677762852857128203439092051840461446284232517632053163019293864382274295245871377880495759939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07d6d2345dbdc520 : q11EdgeS005G022082F04AtanShifted.hi = N3.frac (322094995101529531955216670292009633999949141769354772808267602172381551265183619675609958257683270853142078749833479395077192572203723928740947090949454189016962642880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanShifted_exact : atanS q11EdgeS005G022082F04AtanReduced = q11EdgeS005G022082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082F04AtanReduced q11EdgeS005G022082F04AtanRatio q11EdgeS005G022082F04AtanIndex q11EdgeS005G022082F04AtanSeries q11EdgeS005G022082F04AtanShifted
    q11EdgeS005G022082F04AtanIndex_exact q11EdgeS005G022082F04AtanRatio_exact q11EdgeS005G022082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082F04AtanSeries.lo = N3.frac (-1246214715589352430503125163209944314510948028010017703959539373089559026624146376666130500902697973128169164861021243806820702630921567022634856725079183413) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6d2d054a5bdb08a
  have hBridge9 : q11EdgeS005G022082F04AtanSeries.hi = N3.frac (-1246214715572185663270502863956563874408596079405173819306006894631249438169407167505409714429022965543760244939214703175450150435422479141029468849006391243) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92bfbcacbd1e851a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1246214715589352430503125163209944314510948028010017703959539373089559026624146376666130500902697973128169164861021243806820702630921567022634856725079183413 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (322094995099892381451069191376208875828939463323767110986015163575170084386677762852857128203439092051840461446284232517632053163019293864382274295245871377880495759939547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G022082F04AtanSeries.lo) = N3.frac (322094995099892381451069191376208875828939463323767110986015163575170084386677762852857128203439092051840461446284232517632053163019293864382274295245871377880495759939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1246214715572185663270502863956563874408596079405173819306006894631249438169407167505409714429022965543760244939214703175450150435422479141029468849006391243 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (322094995101529531955216670292009633999949141769354772808267602172381551265183619675609958257683270853142078749833479395077192572203723928740947090949454189016962642880549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G022082F04AtanSeries.hi) = N3.frac (322094995101529531955216670292009633999949141769354772808267602172381551265183619675609958257683270853142078749833479395077192572203723928740947090949454189016962642880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082F04AtanShifted.lo = N3.frac (322094995099892381451069191376208875828939463323767110986015163575170084386677762852857128203439092051840461446284232517632053163019293864382274295245871377880495759939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c7bb7b1752314d1
  have hBridge21 : q11EdgeS005G022082F04AtanShifted.hi = N3.frac (322094995101529531955216670292009633999949141769354772808267602172381551265183619675609958257683270853142078749833479395077192572203723928740947090949454189016962642880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07d6d2345dbdc520
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (322094995099892381451069191376208875828939463323767110986015163575170084386677762852857128203439092051840461446284232517632053163019293864382274295245871377880495759939547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (322094995099892381451069191376208875828939463323767110986015163575170084386677762852857128203439092051840461446284232517632053163019293864382274295245871377880495759939547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G022082F04AtanSeries.lo) = q11EdgeS005G022082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (322094995101529531955216670292009633999949141769354772808267602172381551265183619675609958257683270853142078749833479395077192572203723928740947090949454189016962642880549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (322094995101529531955216670292009633999949141769354772808267602172381551265183619675609958257683270853142078749833479395077192572203723928740947090949454189016962642880549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G022082F04AtanSeries.hi) = q11EdgeS005G022082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b3b2dbaa40854cce : q11EdgeS005G022082F04AtanPositive.lo = N3.frac (2505221042308199097191874226664215763574444512275069855840143326376521909939003593777589009967400634357633900986232572168671490955595604123884025074408815359748286347859931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91d1471502f9186f : q11EdgeS005G022082F04AtanPositive.hi = N3.frac (2505221042309836247705021332040751489429459569742483640941912283587259368848898297016106631700053539069867946348181498779933872227971314913255526930238704782828551053387813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F04AtanPositive_exact : atanP q11EdgeS005G022082F04AtanMagnitude = q11EdgeS005G022082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082F04AtanMagnitude q11EdgeS005G022082F04AtanReduced q11EdgeS005G022082F04AtanShifted q11EdgeS005G022082F04AtanPositive
    q11EdgeS005G022082F04AtanReduced_exact q11EdgeS005G022082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F04AtanMagnitude = N3.frac (8637496116320108111981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1562385095287500000000 < (8637496116320108111981 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G022082F04AtanShifted.lo = N3.frac (322094995099892381451069191376208875828939463323767110986015163575170084386677762852857128203439092051840461446284232517632053163019293864382274295245871377880495759939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c7bb7b1752314d1
  have hBridge24 : q11EdgeS005G022082F04AtanShifted.hi = N3.frac (322094995101529531955216670292009633999949141769354772808267602172381551265183619675609958257683270853142078749833479395077192572203723928740947090949454189016962642880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07d6d2345dbdc520
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (322094995101529531955216670292009633999949141769354772808267602172381551265183619675609958257683270853142078749833479395077192572203723928740947090949454189016962642880549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2505221042308199097191874226664215763574444512275069855840143326376521909939003593777589009967400634357633900986232572168671490955595604123884025074408815359748286347859931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082F04AtanShifted.hi) = N3.frac (2505221042308199097191874226664215763574444512275069855840143326376521909939003593777589009967400634357633900986232572168671490955595604123884025074408815359748286347859931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (322094995099892381451069191376208875828939463323767110986015163575170084386677762852857128203439092051840461446284232517632053163019293864382274295245871377880495759939547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2505221042309836247705021332040751489429459569742483640941912283587259368848898297016106631700053539069867946348181498779933872227971314913255526930238704782828551053387813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082F04AtanShifted.lo) = N3.frac (2505221042309836247705021332040751489429459569742483640941912283587259368848898297016106631700053539069867946348181498779933872227971314913255526930238704782828551053387813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G022082F04AtanPositive.lo = N3.frac (2505221042308199097191874226664215763574444512275069855840143326376521909939003593777589009967400634357633900986232572168671490955595604123884025074408815359748286347859931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3b2dbaa40854cce
  have hBridge46 : q11EdgeS005G022082F04AtanPositive.hi = N3.frac (2505221042309836247705021332040751489429459569742483640941912283587259368848898297016106631700053539069867946348181498779933872227971314913255526930238704782828551053387813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91d1471502f9186f
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2505221042308199097191874226664215763574444512275069855840143326376521909939003593777589009967400634357633900986232572168671490955595604123884025074408815359748286347859931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2505221042308199097191874226664215763574444512275069855840143326376521909939003593777589009967400634357633900986232572168671490955595604123884025074408815359748286347859931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082F04AtanShifted.hi) = q11EdgeS005G022082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2505221042309836247705021332040751489429459569742483640941912283587259368848898297016106631700053539069867946348181498779933872227971314913255526930238704782828551053387813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2505221042309836247705021332040751489429459569742483640941912283587259368848898297016106631700053539069867946348181498779933872227971314913255526930238704782828551053387813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082F04AtanShifted.lo) = q11EdgeS005G022082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G022082F04AtanValue_exact : atanI q11EdgeS005G022082F04AtanArgument = q11EdgeS005G022082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082F04AtanArgument q11EdgeS005G022082F04AtanMagnitude q11EdgeS005G022082F04AtanPositive q11EdgeS005G022082F04AtanValue
    q11EdgeS005G022082F04AtanMagnitude_exact q11EdgeS005G022082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F04AtanArgument = N3.frac (8637496116320108111981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562385095287500000000 ≤ (8637496116320108111981 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G022082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F04AtanPositive.lo = N3.frac (2505221042308199097191874226664215763574444512275069855840143326376521909939003593777589009967400634357633900986232572168671490955595604123884025074408815359748286347859931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3b2dbaa40854cce
  have hBridge10 : q11EdgeS005G022082F04AtanPositive.hi = N3.frac (2505221042309836247705021332040751489429459569742483640941912283587259368848898297016106631700053539069867946348181498779933872227971314913255526930238704782828551053387813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91d1471502f9186f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1530352219719 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2505221042308199097191874226664215763574444512275069855840143326376521909939003593777589009967400634357633900986232572168671490955595604123884025074408815359748286347859931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1454235348658389802328114844487424779216029751420241872507621054279653559088443619939511472914011723439831468918866068751416807166351754847883551743325351962030907857043456 rfl
  have hInt13 : (2505221042308199097191874226664215763574444512275069855840143326376521909939003593777589009967400634357633900986232572168671490955595604123884025074408815359748286347859931 : Int) * 1099511627776 < ((1530352219719 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 345689943488603734472960959877799876687273971284956533770148228873304776593301562246974138765924223323616903719390076251149004858909567540876012774050648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G022082F04AtanPositive.lo) = N3.frac (1530352219719) 1099511627776 := root129_rdn_cert (1530352219719 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1530352219721 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2505221042309836247705021332040751489429459569742483640941912283587259368848898297016106631700053539069867946348181498779933872227971314913255526930238704782828551053387813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1454376082136083786624436370787495332299040962902487426073887882522934893949667490282454612197151854078270486405674330772606787807956317948450582151016742237953751030693887 rfl
  have hInt17 : (2505221042309836247705021332040751489429459569742483640941912283587259368848898297016106631700053539069867946348181498779933872227971314913255526930238704782828551053387813 : Int) * 1099511627776 ≤ (1530352219721 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 345549210010909750176639433577729323604262759802710980203881400630023441732077691904030999482784092685177886232581814229959024217305004440308982366359257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G022082F04AtanPositive.hi) = N3.frac (1530352219721) 1099511627776 := root129_rup_cert (1530352219721 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G022082F04AtanValue.lo = N3.frac (1530352219719) (1099511627776) := by simp only [q11EdgeS005G022082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G022082F04AtanValue.hi = N3.frac (1530352219721) (1099511627776) := by simp only [q11EdgeS005G022082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1530352219719 : Int) * 1099511627776 = (1530352219719 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G022082F04AtanPositive.lo) = q11EdgeS005G022082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1530352219721 : Int) * 1099511627776 = (1530352219721 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G022082F04AtanPositive.hi) = q11EdgeS005G022082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G022082F04 : EV := ⟨⟨((4400806677459 : Rat) / 1099511627776), ((4400806677651 : Rat) / 1099511627776)⟩, ⟨((1740840508751 : Rat) / 1099511627776), ((3481681017581 : Rat) / 2199023255552)⟩, ⟨((1530352219719 : Rat) / 1099511627776), ((1530352219721 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G022082F04AtU_exact : edge q11EdgeS005G022082F04U q11EdgeS005G022082Y = q11EdgeS005G022082F04 := by
  refine q11Edge082_exact q11EdgeS005G022082F04U q11EdgeS005G022082Y q11EdgeS005G022082F04LogArgument q11EdgeS005G022082F04AtanArgument q11EdgeS005G022082F04LogValue q11EdgeS005G022082F04AtanValue q11EdgeS005G022082F04
    q11EdgeS005G022082F04LogArgument_exact q11EdgeS005G022082F04AtanArgument_exact q11EdgeS005G022082F04LogValue_exact q11EdgeS005G022082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F04U = N3.frac (8637496116320108111981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1802050350894318845000 ≤ (8637496116320108111981 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G022082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082F04LogValue.lo = N3.frac (1740840508751) (549755813888) := by simp only [q11EdgeS005G022082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082F04LogValue.hi = N3.frac (3481681017581) (1099511627776) := by simp only [q11EdgeS005G022082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1740840508751 : Int) * (1099511627776 : Int) = (1740840508751 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.lo) = N3.frac (1740840508751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3481681017581 : Int) * (2199023255552 : Int) = (3481681017581 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.hi) = N3.frac (3481681017581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082F04AtanValue.lo = N3.frac (1530352219719) (1099511627776) := by simp only [q11EdgeS005G022082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082F04AtanValue.hi = N3.frac (1530352219721) (1099511627776) := by simp only [q11EdgeS005G022082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1740840508751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (641328880975 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.lo) - (1 : Rat)) = N3.frac (641328880975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8637496116320108111981 : Int) * (641328880975 : Int) * (79255012585844979624668089548800 : Int) = (221579028748219334813911788818459 : Int) * 1802050350894318845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.lo) - (1 : Rat))) = N3.frac (221579028748219334813911788818459) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (1530352219719 : Int) * (12383595716538278066354388992 : Int) = (14943746866431918446713828125 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082F04AtanValue.lo) = N3.frac (14943746866431918446713828125) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((221579028748219334813911788818459 : Int) * 12383595716538278066354388992 + (14943746866431918446713828125 : Int) * 79255012585844979624668089548800) * (79255012585844979624668089548800 : Int) = (317219008693383612872880288818459 : Int) * 79255012585844979624668089548800 * 12383595716538278066354388992 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F04AtanValue.lo)) = N3.frac (317219008693383612872880288818459) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3481681017581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1282657762029 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.hi) - (1 : Rat)) = N3.frac (1282657762029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (8637496116320108111981 : Int) * (1282657762029 : Int) * (3962750629292248981233404477440000 : Int) = (11078951438093328933884877981769449 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.hi) - (1 : Rat))) = N3.frac (11078951438093328933884877981769449) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (1530352219721 : Int) * (12383595716538278066354388992 : Int) = (14943746866451448260404921875 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082F04AtanValue.hi) = N3.frac (14943746866451448260404921875) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((11078951438093328933884877981769449 : Int) * 12383595716538278066354388992 + (14943746866451448260404921875 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (15860950435357792377214452981769449 : Int) * 3962750629292248981233404477440000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F04AtanValue.hi)) = N3.frac (15860950435357792377214452981769449) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (79255012585844979624668089548800 : Nat) := by decide +kernel
  have hInt79 : (4400806677459 : Int) * 79255012585844979624668089548800 ≤ (317219008693383612872880288818459 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (317219008693383612872880288818459 : Int) * 1099511627776 < ((4400806677459 : Int)+1) * 79255012585844979624668089548800 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F04AtanValue.lo))) = N3.frac (4400806677459) 1099511627776 := root129_rdn_cert (4400806677459 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt83 : ((4400806677651 : Int)-1) * 3962750629292248981233404477440000 < (15860950435357792377214452981769449 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (15860950435357792377214452981769449 : Int) * 1099511627776 ≤ (4400806677651 : Int) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F04AtanValue.hi))) = N3.frac (4400806677651) 1099511627776 := root129_rup_cert (4400806677651 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082F04.g.lo = N3.frac (4400806677459) (1099511627776) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4400806677459 : Int) * 1099511627776 = (4400806677459 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F04AtanValue.lo))) = q11EdgeS005G022082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082F04.g.hi = N3.frac (4400806677651) (1099511627776) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4400806677651 : Int) * 1099511627776 = (4400806677651 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F04AtanValue.hi))) = q11EdgeS005G022082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082F04.l.lo = N3.frac (1740840508751) (1099511627776) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1740840508751 : Int) * 1099511627776 = (1740840508751 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.lo) = q11EdgeS005G022082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082F04.l.hi = N3.frac (3481681017581) (2199023255552) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3481681017581 : Int) * 2199023255552 = (3481681017581 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F04LogValue.hi) = q11EdgeS005G022082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082F04.a.lo = N3.frac (1530352219719) (1099511627776) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1530352219719 : Int) * 1099511627776 = (1530352219719 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082F04AtanValue.lo = q11EdgeS005G022082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082F04.a.hi = N3.frac (1530352219721) (1099511627776) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1530352219721 : Int) * 1099511627776 = (1530352219721 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082F04AtanValue.hi = q11EdgeS005G022082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082F04_exact : edge (q11EdgeS005G022082X + frequencyEdge 4) q11EdgeS005G022082Y = q11EdgeS005G022082F04 := by
  rw [q11EdgeS005G022082F04U_exact]
  exact q11EdgeS005G022082F04AtU_exact

end Li2Lean.P0.Q11Data
end
