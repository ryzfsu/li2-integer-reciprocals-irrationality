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

def q11EdgeS005G022082F02U : Rat := ((5033395414531470421981 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082F02LogArgument : Rat := ((27776116585002963420341737449708662207964361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082F02AtanArgument : Rat := ((5033395414531470421981 : Rat) / 1562385095287500000000)
theorem q11EdgeS005G022082F02U_exact : q11EdgeS005G022082X + frequencyEdge 2 = q11EdgeS005G022082F02U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 2 + (5 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (5033395414531470421981 : Int) * 1802050350894318845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X + frequencyEdge 2) = N3.frac (5033395414531470421981) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082F02U = N3.frac (5033395414531470421981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5033395414531470421981 : Int) * 1802050350894318845000 = (5033395414531470421981 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X + frequencyEdge 2) = q11EdgeS005G022082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082F02LogArgument_exact : q11EdgeS005G022082F02U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082F02LogArgument := by
  have hBridge1 : q11EdgeS005G022082F02U = N3.frac (5033395414531470421981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5033395414531470421981 : Int) * (5033395414531470421981 : Int) * (3247385467158337676087497696522134025000000 : Int) = (25335069399026432965634081199708662207964361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F02U * q11EdgeS005G022082F02U) = N3.frac (25335069399026432965634081199708662207964361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02U ^ 2) = (q11EdgeS005G022082F02U * q11EdgeS005G022082F02U) := pow_two q11EdgeS005G022082F02U
  have hBridge8 : (q11EdgeS005G022082F02U ^ 2) = N3.frac (25335069399026432965634081199708662207964361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((25335069399026432965634081199708662207964361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (27776116585002963420341737449708662207964361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082F02U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (27776116585002963420341737449708662207964361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082F02LogArgument = N3.frac (27776116585002963420341737449708662207964361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27776116585002963420341737449708662207964361 : Int) * 3247385467158337676087497696522134025000000 = (27776116585002963420341737449708662207964361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082F02U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082F02AtanArgument_exact : q11EdgeS005G022082F02U / q11EdgeS005G022082Y = q11EdgeS005G022082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G022082F02U = N3.frac (5033395414531470421981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5033395414531470421981 : Int) * 360410070178863769 * (1562385095287500000000 : Int) = (5033395414531470421981 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F02U / q11EdgeS005G022082Y) = N3.frac (5033395414531470421981) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082F02AtanArgument = N3.frac (5033395414531470421981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5033395414531470421981 : Int) * 1562385095287500000000 = (5033395414531470421981 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082F02U / q11EdgeS005G022082Y) = q11EdgeS005G022082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082F02LogK : Int := 3
def q11EdgeS005G022082F02LogDown : Rat := ((587783685301 : Rat) / 549755813888)
def q11EdgeS005G022082F02LogUp : Rat := ((1175567370603 : Rat) / 1099511627776)
def q11EdgeS005G022082F02LogY : Rat := ((38027871413 : Rat) / 1137539499189)
theorem q11EdgeS005G022082F02LogK_exact : logRed q11EdgeS005G022082F02LogArgument = q11EdgeS005G022082F02LogK := by
  have hBridge1 : q11EdgeS005G022082F02LogArgument = N3.frac (27776116585002963420341737449708662207964361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (30506314737661248545284391186404932949241 : Int) * 27776116585002963420341737449708662207964361 + (-260932052354583490558424643124494296299150 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082F02LogArgument.num = (27776116585002963420341737449708662207964361 : Int) ∧ q11EdgeS005G022082F02LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (30506314737661248545284391186404932949241) (-260932052354583490558424643124494296299150) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 27776116585002963420341737449708662207964361 := by decide +kernel
  have hInt6 : (27776116585002963420341737449708662207964361 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 27776116585002963420341737449708662207964361 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3247385467158337676087497696522134025000000 := by decide +kernel
  have hInt9 : (3247385467158337676087497696522134025000000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3247385467158337676087497696522134025000000 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25979083737266701408699981572177072200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27776116585002963420341737449708662207964361 : Int) * 1 * (25979083737266701408699981572177072200000000 : Int) = (27776116585002963420341737449708662207964361 : Int) * 3247385467158337676087497696522134025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F02LogArgument / pow2z (3 : Int)) = N3.frac (27776116585002963420341737449708662207964361) (25979083737266701408699981572177072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25979083737266701408699981572177072200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (27776116585002963420341737449708662207964361 : Int) * 3 ≤ (4 : Int) * 25979083737266701408699981572177072200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G022082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (25979083737266701408699981572177072200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 25979083737266701408699981572177072200000000 ≤ (27776116585002963420341737449708662207964361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G022082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 141 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27776116585002963420341737449708662207964361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G022082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G022082F02LogDown_exact : rdn (q11EdgeS005G022082F02LogArgument / pow2z q11EdgeS005G022082F02LogK) = q11EdgeS005G022082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G022082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F02LogArgument = N3.frac (27776116585002963420341737449708662207964361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25979083737266701408699981572177072200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27776116585002963420341737449708662207964361 : Int) * 1 * (25979083737266701408699981572177072200000000 : Int) = (27776116585002963420341737449708662207964361 : Int) * 3247385467158337676087497696522134025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F02LogArgument / pow2z q11EdgeS005G022082F02LogK) = N3.frac (27776116585002963420341737449708662207964361) (25979083737266701408699981572177072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25979083737266701408699981572177072200000000 : Nat) := by decide +kernel
  have hInt17 : (1175567370602 : Int) * 25979083737266701408699981572177072200000000 ≤ (27776116585002963420341737449708662207964361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (27776116585002963420341737449708662207964361 : Int) * 1099511627776 < ((1175567370602 : Int)+1) * 25979083737266701408699981572177072200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082F02LogArgument / pow2z q11EdgeS005G022082F02LogK)) = N3.frac (1175567370602) 1099511627776 := root129_rdn_cert (1175567370602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082F02LogDown = N3.frac (587783685301) (549755813888) := by simp only [q11EdgeS005G022082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1175567370602 : Int) * 549755813888 = (587783685301 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082F02LogArgument / pow2z q11EdgeS005G022082F02LogK)) = q11EdgeS005G022082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082F02LogUp_exact : rup (q11EdgeS005G022082F02LogArgument / pow2z q11EdgeS005G022082F02LogK) = q11EdgeS005G022082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G022082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F02LogArgument = N3.frac (27776116585002963420341737449708662207964361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25979083737266701408699981572177072200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27776116585002963420341737449708662207964361 : Int) * 1 * (25979083737266701408699981572177072200000000 : Int) = (27776116585002963420341737449708662207964361 : Int) * 3247385467158337676087497696522134025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F02LogArgument / pow2z q11EdgeS005G022082F02LogK) = N3.frac (27776116585002963420341737449708662207964361) (25979083737266701408699981572177072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25979083737266701408699981572177072200000000 : Nat) := by decide +kernel
  have hInt17 : ((1175567370603 : Int)-1) * 25979083737266701408699981572177072200000000 < (27776116585002963420341737449708662207964361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (27776116585002963420341737449708662207964361 : Int) * 1099511627776 ≤ (1175567370603 : Int) * 25979083737266701408699981572177072200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082F02LogArgument / pow2z q11EdgeS005G022082F02LogK)) = N3.frac (1175567370603) 1099511627776 := root129_rup_cert (1175567370603 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082F02LogUp = N3.frac (1175567370603) (1099511627776) := by simp only [q11EdgeS005G022082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1175567370603 : Int) * 1099511627776 = (1175567370603 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082F02LogArgument / pow2z q11EdgeS005G022082F02LogK)) = q11EdgeS005G022082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082F02LogY_exact : logCoordinate q11EdgeS005G022082F02LogDown = q11EdgeS005G022082F02LogY := by
  have hBridge1 : q11EdgeS005G022082F02LogDown = N3.frac (587783685301) (549755813888) := by simp only [q11EdgeS005G022082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((587783685301 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (38027871413 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082F02LogDown - (1 : Rat)) = N3.frac (38027871413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((587783685301 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1137539499189 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082F02LogDown + (1 : Rat)) = N3.frac (1137539499189) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38027871413 : Int) * 549755813888 * (1137539499189 : Int) = (38027871413 : Int) * 549755813888 * (1137539499189 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082F02LogDown - (1 : Rat)) / (q11EdgeS005G022082F02LogDown + (1 : Rat))) = N3.frac (38027871413) (1137539499189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082F02LogDown = ((q11EdgeS005G022082F02LogDown - (1 : Rat)) / (q11EdgeS005G022082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082F02LogDown = N3.frac (38027871413) (1137539499189) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38027871413 : Int) * 1137539499189 = (38027871413 : Int) * 1137539499189 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082F02LogDown = q11EdgeS005G022082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082F02LogH0 : Rat := ((66537756621853094476428498614910594091314249145519394375927133026086089748545143958597822347362432717406559139154680397692 : Rat) / 66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685)
def q11EdgeS005G022082F02LogH1 : Rat := ((17145233780236572630891299333827899996456584897041617526177134155010284341866615460513134933408703 : Rat) / 51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485)
def q11EdgeS005G022082F02LogH2 : Rat := ((7950916396110387811838193566962495642169098950987077505092766171064856032 : Rat) / 39722845332829844158731975489253581714309434103439132905322068732492633285)
def q11EdgeS005G022082F02LogH3 : Rat := ((6144903245414431366530477953382981473373152910125 : Rat) / 42976932419650751626850171171215277161946872121919)
def q11EdgeS005G022082F02LogH4 : Rat := ((527665640940911230066076 : Rat) / 4744652411455590082744977)
def q11EdgeS005G022082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082F02LogP1 : Rat := ((1446119004203662616569 : Rat) / 1293996112215160931657721)
def q11EdgeS005G022082F02LogP2 : Rat := ((2091260174318992776491070815939731513331761 : Rat) / 1674425938427951362085071604073322486829098913841)
def q11EdgeS005G022082F02LogP3 : Rat := ((3024211080816959731250811069773013532925698451498536552232548009 : Rat) / 2166700654517991499567198663050195366235060042005770885744840112681416361)
def q11EdgeS005G022082F02LogP4 : Rat := ((4373369116692704054640676119430372057986474211705300566866189796459231702078851361121 : Rat) / 2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281)
def q11EdgeS005G022082F02LogP5 : Rat := ((6324412192046704759091428530997310333427293047641665128843912950705154034061749919789159188447929977013849 : Rat) / 3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601)
def q11EdgeS005G022082F02LogP6 : Rat := ((9145852661336083742992473394873798671777757074078793652626734962580874274933037052713780515178954837340784187216728512489864081 : Rat) / 4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321)
theorem q11EdgeS005G022082F02LogH6_exact : hsum (q11EdgeS005G022082F02LogY ^ 2) 6 0 = q11EdgeS005G022082F02LogH6 := by
  have hBridge1 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge8 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082F02LogH5_exact : hsum (q11EdgeS005G022082F02LogY ^ 2) 5 1 = q11EdgeS005G022082F02LogH5 := by
  have hBridge1 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge8 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1446119004203662616569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1293996112215160931657721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH6)) = q11EdgeS005G022082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 5 0 q11EdgeS005G022082F02LogH6 q11EdgeS005G022082F02LogH5 q11EdgeS005G022082F02LogH6_exact hBridge32
theorem q11EdgeS005G022082F02LogH4_exact : hsum (q11EdgeS005G022082F02LogY ^ 2) 4 2 = q11EdgeS005G022082F02LogH4 := by
  have hBridge1 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge8 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F02LogH4 = N3.frac (527665640940911230066076) (4744652411455590082744977) := by simp only [q11EdgeS005G022082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14233957234366770248234931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1446119004203662616569 : Int) * (1 : Int) * (14233957234366770248234931 : Int) = (1446119004203662616569 : Int) * 1293996112215160931657721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH5) = N3.frac (1446119004203662616569) (14233957234366770248234931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14233957234366770248234931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4744652411455590082744977 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14233957234366770248234931 + (1446119004203662616569 : Int) * 9) * (4744652411455590082744977 : Int) = (527665640940911230066076 : Int) * 9 * 14233957234366770248234931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH5)) = N3.frac (527665640940911230066076) (4744652411455590082744977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4744652411455590082744977 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4744652411455590082744977 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (527665640940911230066076 : Int) * 4744652411455590082744977 = (527665640940911230066076 : Int) * 4744652411455590082744977 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH5)) = q11EdgeS005G022082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 4 1 q11EdgeS005G022082F02LogH5 q11EdgeS005G022082F02LogH4 q11EdgeS005G022082F02LogH5_exact hBridge32
theorem q11EdgeS005G022082F02LogH3_exact : hsum (q11EdgeS005G022082F02LogY ^ 2) 3 3 = q11EdgeS005G022082F02LogH3 := by
  have hBridge1 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge8 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F02LogH3 = N3.frac (6144903245414431366530477953382981473373152910125) (42976932419650751626850171171215277161946872121919) := by simp only [q11EdgeS005G022082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F02LogH4 = N3.frac (527665640940911230066076) (4744652411455590082744977) := by simp only [q11EdgeS005G022082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4744652411455590082744977 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6139561774235821660978595881602182451706696017417 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1446119004203662616569 : Int) * (527665640940911230066076 : Int) * (6139561774235821660978595881602182451706696017417 : Int) = (763067311229957935983153111542717380922413244 : Int) * 1293996112215160931657721 * 4744652411455590082744977 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH4) = N3.frac (763067311229957935983153111542717380922413244) (6139561774235821660978595881602182451706696017417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6139561774235821660978595881602182451706696017417 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (42976932419650751626850171171215277161946872121919 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6139561774235821660978595881602182451706696017417 + (763067311229957935983153111542717380922413244 : Int) * 7) * (42976932419650751626850171171215277161946872121919 : Int) = (6144903245414431366530477953382981473373152910125 : Int) * 7 * 6139561774235821660978595881602182451706696017417 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH4)) = N3.frac (6144903245414431366530477953382981473373152910125) (42976932419650751626850171171215277161946872121919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42976932419650751626850171171215277161946872121919 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42976932419650751626850171171215277161946872121919 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6144903245414431366530477953382981473373152910125 : Int) * 42976932419650751626850171171215277161946872121919 = (6144903245414431366530477953382981473373152910125 : Int) * 42976932419650751626850171171215277161946872121919 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH4)) = q11EdgeS005G022082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 3 2 q11EdgeS005G022082F02LogH4 q11EdgeS005G022082F02LogH3 q11EdgeS005G022082F02LogH4_exact hBridge32
theorem q11EdgeS005G022082F02LogH2_exact : hsum (q11EdgeS005G022082F02LogY ^ 2) 2 4 = q11EdgeS005G022082F02LogH2 := by
  have hBridge1 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge8 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F02LogH2 = N3.frac (7950916396110387811838193566962495642169098950987077505092766171064856032) (39722845332829844158731975489253581714309434103439132905322068732492633285) := by simp only [q11EdgeS005G022082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F02LogH3 = N3.frac (6144903245414431366530477953382981473373152910125) (42976932419650751626850171171215277161946872121919) := by simp only [q11EdgeS005G022082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42976932419650751626850171171215277161946872121919 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7944569066565968831746395097850716342861886820687826581064413746498526657 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1446119004203662616569 : Int) * (6144903245414431366530477953382981473373152910125 : Int) * (7944569066565968831746395097850716342861886820687826581064413746498526657 : Int) = (1269465908883796018359693822355859861442426059850184805670484913265875 : Int) * 1293996112215160931657721 * 42976932419650751626850171171215277161946872121919 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH3) = N3.frac (1269465908883796018359693822355859861442426059850184805670484913265875) (7944569066565968831746395097850716342861886820687826581064413746498526657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7944569066565968831746395097850716342861886820687826581064413746498526657 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39722845332829844158731975489253581714309434103439132905322068732492633285 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7944569066565968831746395097850716342861886820687826581064413746498526657 + (1269465908883796018359693822355859861442426059850184805670484913265875 : Int) * 5) * (39722845332829844158731975489253581714309434103439132905322068732492633285 : Int) = (7950916396110387811838193566962495642169098950987077505092766171064856032 : Int) * 5 * 7944569066565968831746395097850716342861886820687826581064413746498526657 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH3)) = N3.frac (7950916396110387811838193566962495642169098950987077505092766171064856032) (39722845332829844158731975489253581714309434103439132905322068732492633285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39722845332829844158731975489253581714309434103439132905322068732492633285 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39722845332829844158731975489253581714309434103439132905322068732492633285 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7950916396110387811838193566962495642169098950987077505092766171064856032 : Int) * 39722845332829844158731975489253581714309434103439132905322068732492633285 = (7950916396110387811838193566962495642169098950987077505092766171064856032 : Int) * 39722845332829844158731975489253581714309434103439132905322068732492633285 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH3)) = q11EdgeS005G022082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 2 3 q11EdgeS005G022082F02LogH3 q11EdgeS005G022082F02LogH2 q11EdgeS005G022082F02LogH3_exact hBridge32
theorem q11EdgeS005G022082F02LogH1_exact : hsum (q11EdgeS005G022082F02LogY ^ 2) 1 5 = q11EdgeS005G022082F02LogH1 := by
  have hBridge1 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge8 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F02LogH1 = N3.frac (17145233780236572630891299333827899996456584897041617526177134155010284341866615460513134933408703) (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485) := by simp only [q11EdgeS005G022082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F02LogH2 = N3.frac (7950916396110387811838193566962495642169098950987077505092766171064856032) (39722845332829844158731975489253581714309434103439132905322068732492633285) := by simp only [q11EdgeS005G022082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39722845332829844158731975489253581714309434103439132905322068732492633285 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1446119004203662616569 : Int) * (7950916396110387811838193566962495642169098950987077505092766171064856032 : Int) * (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 : Int) = (11497971301249727933862393126135304438905802950553295965650657232898796405872388164476402794208 : Int) * 1293996112215160931657721 * 39722845332829844158731975489253581714309434103439132905322068732492633285 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH2) = N3.frac (11497971301249727933862393126135304438905802950553295965650657232898796405872388164476402794208) (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 + (11497971301249727933862393126135304438905802950553295965650657232898796405872388164476402794208 : Int) * 3) * (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 : Int) = (17145233780236572630891299333827899996456584897041617526177134155010284341866615460513134933408703 : Int) * 3 * 51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH2)) = N3.frac (17145233780236572630891299333827899996456584897041617526177134155010284341866615460513134933408703) (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17145233780236572630891299333827899996456584897041617526177134155010284341866615460513134933408703 : Int) * 51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 = (17145233780236572630891299333827899996456584897041617526177134155010284341866615460513134933408703 : Int) * 51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH2)) = q11EdgeS005G022082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 1 4 q11EdgeS005G022082F02LogH2 q11EdgeS005G022082F02LogH1 q11EdgeS005G022082F02LogH2_exact hBridge32
theorem q11EdgeS005G022082F02LogH0_exact : hsum (q11EdgeS005G022082F02LogY ^ 2) 0 6 = q11EdgeS005G022082F02LogH0 := by
  have hBridge1 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge8 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F02LogH0 = N3.frac (66537756621853094476428498614910594091314249145519394375927133026086089748545143958597822347362432717406559139154680397692) (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685) := by simp only [q11EdgeS005G022082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F02LogH1 = N3.frac (17145233780236572630891299333827899996456584897041617526177134155010284341866615460513134933408703) (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485) := by simp only [q11EdgeS005G022082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1446119004203662616569 : Int) * (17145233780236572630891299333827899996456584897041617526177134155010284341866615460513134933408703 : Int) * (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 : Int) = (24794048401114710470728372926737000511230996808564080392045604464487217996004078800777501037094853867222788027256600007 : Int) * 1293996112215160931657721 * 51401207426805968708872310822105294076053037282273192690634450493332156636382229217045975591843485 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH1) = N3.frac (24794048401114710470728372926737000511230996808564080392045604464487217996004078800777501037094853867222788027256600007) (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 + (24794048401114710470728372926737000511230996808564080392045604464487217996004078800777501037094853867222788027256600007 : Int) * 1) * (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 : Int) = (66537756621853094476428498614910594091314249145519394375927133026086089748545143958597822347362432717406559139154680397692 : Int) * 1 * 66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH1)) = N3.frac (66537756621853094476428498614910594091314249145519394375927133026086089748545143958597822347362432717406559139154680397692) (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66537756621853094476428498614910594091314249145519394375927133026086089748545143958597822347362432717406559139154680397692 : Int) * 66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 = (66537756621853094476428498614910594091314249145519394375927133026086089748545143958597822347362432717406559139154680397692 : Int) * 66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082F02LogY ^ 2) * q11EdgeS005G022082F02LogH1)) = q11EdgeS005G022082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 0 5 q11EdgeS005G022082F02LogH1 q11EdgeS005G022082F02LogH0 q11EdgeS005G022082F02LogH1_exact hBridge32
theorem q11EdgeS005G022082F02LogP0_exact : (q11EdgeS005G022082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082F02LogP0 := by
  have hBridge1 : q11EdgeS005G022082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082F02LogP1_exact : (q11EdgeS005G022082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082F02LogP1 := by
  have hBridge1 : q11EdgeS005G022082F02LogP1 = N3.frac (1446119004203662616569) (1293996112215160931657721) := by simp only [q11EdgeS005G022082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge10 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1446119004203662616569 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1 * 1293996112215160931657721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F02LogP0 * (q11EdgeS005G022082F02LogY ^ 2)) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1446119004203662616569 : Int) * 1293996112215160931657721 = (1446119004203662616569 : Int) * 1293996112215160931657721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F02LogP0 * (q11EdgeS005G022082F02LogY ^ 2)) = q11EdgeS005G022082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 0 q11EdgeS005G022082F02LogP0 q11EdgeS005G022082F02LogP1 q11EdgeS005G022082F02LogP0_exact hBridge19
theorem q11EdgeS005G022082F02LogP2_exact : (q11EdgeS005G022082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082F02LogP2 := by
  have hBridge1 : q11EdgeS005G022082F02LogP2 = N3.frac (2091260174318992776491070815939731513331761) (1674425938427951362085071604073322486829098913841) := by simp only [q11EdgeS005G022082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F02LogP1 = N3.frac (1446119004203662616569) (1293996112215160931657721) := by simp only [q11EdgeS005G022082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge10 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge9.trans hBridge8
  have hInt11 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1674425938427951362085071604073322486829098913841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1446119004203662616569 : Int) * (1446119004203662616569 : Int) * (1674425938427951362085071604073322486829098913841 : Int) = (2091260174318992776491070815939731513331761 : Int) * 1293996112215160931657721 * 1293996112215160931657721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F02LogP1 * (q11EdgeS005G022082F02LogY ^ 2)) = N3.frac (2091260174318992776491070815939731513331761) (1674425938427951362085071604073322486829098913841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1674425938427951362085071604073322486829098913841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1674425938427951362085071604073322486829098913841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2091260174318992776491070815939731513331761 : Int) * 1674425938427951362085071604073322486829098913841 = (2091260174318992776491070815939731513331761 : Int) * 1674425938427951362085071604073322486829098913841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F02LogP1 * (q11EdgeS005G022082F02LogY ^ 2)) = q11EdgeS005G022082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 1 q11EdgeS005G022082F02LogP1 q11EdgeS005G022082F02LogP2 q11EdgeS005G022082F02LogP1_exact hBridge19
theorem q11EdgeS005G022082F02LogP3_exact : (q11EdgeS005G022082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082F02LogP3 := by
  have hBridge1 : q11EdgeS005G022082F02LogP3 = N3.frac (3024211080816959731250811069773013532925698451498536552232548009) (2166700654517991499567198663050195366235060042005770885744840112681416361) := by simp only [q11EdgeS005G022082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F02LogP2 = N3.frac (2091260174318992776491070815939731513331761) (1674425938427951362085071604073322486829098913841) := by simp only [q11EdgeS005G022082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge10 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge9.trans hBridge8
  have hInt11 : (1674425938427951362085071604073322486829098913841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2166700654517991499567198663050195366235060042005770885744840112681416361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2091260174318992776491070815939731513331761 : Int) * (1446119004203662616569 : Int) * (2166700654517991499567198663050195366235060042005770885744840112681416361 : Int) = (3024211080816959731250811069773013532925698451498536552232548009 : Int) * 1674425938427951362085071604073322486829098913841 * 1293996112215160931657721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F02LogP2 * (q11EdgeS005G022082F02LogY ^ 2)) = N3.frac (3024211080816959731250811069773013532925698451498536552232548009) (2166700654517991499567198663050195366235060042005770885744840112681416361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2166700654517991499567198663050195366235060042005770885744840112681416361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2166700654517991499567198663050195366235060042005770885744840112681416361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3024211080816959731250811069773013532925698451498536552232548009 : Int) * 2166700654517991499567198663050195366235060042005770885744840112681416361 = (3024211080816959731250811069773013532925698451498536552232548009 : Int) * 2166700654517991499567198663050195366235060042005770885744840112681416361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F02LogP2 * (q11EdgeS005G022082F02LogY ^ 2)) = q11EdgeS005G022082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 2 q11EdgeS005G022082F02LogP2 q11EdgeS005G022082F02LogP3 q11EdgeS005G022082F02LogP2_exact hBridge19
theorem q11EdgeS005G022082F02LogP4_exact : (q11EdgeS005G022082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082F02LogP4 := by
  have hBridge1 : q11EdgeS005G022082F02LogP4 = N3.frac (4373369116692704054640676119430372057986474211705300566866189796459231702078851361121) (2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281) := by simp only [q11EdgeS005G022082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F02LogP3 = N3.frac (3024211080816959731250811069773013532925698451498536552232548009) (2166700654517991499567198663050195366235060042005770885744840112681416361) := by simp only [q11EdgeS005G022082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge10 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge9.trans hBridge8
  have hInt11 : (2166700654517991499567198663050195366235060042005770885744840112681416361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3024211080816959731250811069773013532925698451498536552232548009 : Int) * (1446119004203662616569 : Int) * (2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281 : Int) = (4373369116692704054640676119430372057986474211705300566866189796459231702078851361121 : Int) * 2166700654517991499567198663050195366235060042005770885744840112681416361 * 1293996112215160931657721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F02LogP3 * (q11EdgeS005G022082F02LogY ^ 2)) = N3.frac (4373369116692704054640676119430372057986474211705300566866189796459231702078851361121) (2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4373369116692704054640676119430372057986474211705300566866189796459231702078851361121 : Int) * 2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281 = (4373369116692704054640676119430372057986474211705300566866189796459231702078851361121 : Int) * 2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F02LogP3 * (q11EdgeS005G022082F02LogY ^ 2)) = q11EdgeS005G022082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 3 q11EdgeS005G022082F02LogP3 q11EdgeS005G022082F02LogP4 q11EdgeS005G022082F02LogP3_exact hBridge19
theorem q11EdgeS005G022082F02LogP5_exact : (q11EdgeS005G022082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082F02LogP5 := by
  have hBridge1 : q11EdgeS005G022082F02LogP5 = N3.frac (6324412192046704759091428530997310333427293047641665128843912950705154034061749919789159188447929977013849) (3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601) := by simp only [q11EdgeS005G022082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F02LogP4 = N3.frac (4373369116692704054640676119430372057986474211705300566866189796459231702078851361121) (2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281) := by simp only [q11EdgeS005G022082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge10 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge9.trans hBridge8
  have hInt11 : (2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4373369116692704054640676119430372057986474211705300566866189796459231702078851361121 : Int) * (1446119004203662616569 : Int) * (3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601 : Int) = (6324412192046704759091428530997310333427293047641665128843912950705154034061749919789159188447929977013849 : Int) * 2803702223280325565938489681205743313239256579033083237670970026909026725620848866384325941373281 * 1293996112215160931657721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F02LogP4 * (q11EdgeS005G022082F02LogY ^ 2)) = N3.frac (6324412192046704759091428530997310333427293047641665128843912950705154034061749919789159188447929977013849) (3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6324412192046704759091428530997310333427293047641665128843912950705154034061749919789159188447929977013849 : Int) * 3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601 = (6324412192046704759091428530997310333427293047641665128843912950705154034061749919789159188447929977013849 : Int) * 3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F02LogP4 * (q11EdgeS005G022082F02LogY ^ 2)) = q11EdgeS005G022082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 4 q11EdgeS005G022082F02LogP4 q11EdgeS005G022082F02LogP5 q11EdgeS005G022082F02LogP4_exact hBridge19
theorem q11EdgeS005G022082F02LogP6_exact : (q11EdgeS005G022082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082F02LogP6 := by
  have hBridge1 : q11EdgeS005G022082F02LogP6 = N3.frac (9145852661336083742992473394873798671777757074078793652626734962580874274933037052713780515178954837340784187216728512489864081) (4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321) := by simp only [q11EdgeS005G022082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F02LogP5 = N3.frac (6324412192046704759091428530997310333427293047641665128843912950705154034061749919789159188447929977013849) (3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601) := by simp only [q11EdgeS005G022082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge10 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge9.trans hBridge8
  have hInt11 : (3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6324412192046704759091428530997310333427293047641665128843912950705154034061749919789159188447929977013849 : Int) * (1446119004203662616569 : Int) * (4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321 : Int) = (9145852661336083742992473394873798671777757074078793652626734962580874274933037052713780515178954837340784187216728512489864081 : Int) * 3627979776733744350870423831380937659498346444475136197938277495724814683484498538898020627981382065283963800970586752601 * 1293996112215160931657721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F02LogP5 * (q11EdgeS005G022082F02LogY ^ 2)) = N3.frac (9145852661336083742992473394873798671777757074078793652626734962580874274933037052713780515178954837340784187216728512489864081) (4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9145852661336083742992473394873798671777757074078793652626734962580874274933037052713780515178954837340784187216728512489864081 : Int) * 4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321 = (9145852661336083742992473394873798671777757074078793652626734962580874274933037052713780515178954837340784187216728512489864081 : Int) * 4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F02LogP5 * (q11EdgeS005G022082F02LogY ^ 2)) = q11EdgeS005G022082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02LogY ^ 2) 5 q11EdgeS005G022082F02LogP5 q11EdgeS005G022082F02LogP6 q11EdgeS005G022082F02LogP5_exact hBridge19
def q11EdgeS005G022082F02LogPositive : QI := ⟨((2359910762181 : Rat) / 1099511627776), ((2359910762183 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082F02LogPositive_exact : logPos q11EdgeS005G022082F02LogArgument q11EdgeS005G022082F02LogK = q11EdgeS005G022082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082F02LogArgument q11EdgeS005G022082F02LogK q11EdgeS005G022082F02LogDown q11EdgeS005G022082F02LogUp q11EdgeS005G022082F02LogY q11EdgeS005G022082F02LogH0 q11EdgeS005G022082F02LogP6 q11EdgeS005G022082F02LogPositive
    q11EdgeS005G022082F02LogDown_exact q11EdgeS005G022082F02LogUp_exact q11EdgeS005G022082F02LogY_exact q11EdgeS005G022082F02LogH0_exact q11EdgeS005G022082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F02LogDown = N3.frac (587783685301) (549755813888) := by simp only [q11EdgeS005G022082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082F02LogUp = N3.frac (1175567370603) (1099511627776) := by simp only [q11EdgeS005G022082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082F02LogY = N3.frac (38027871413) (1137539499189) := by simp only [q11EdgeS005G022082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082F02LogH0 = N3.frac (66537756621853094476428498614910594091314249145519394375927133026086089748545143958597822347362432717406559139154680397692) (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685) := by simp only [q11EdgeS005G022082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082F02LogP6 = N3.frac (9145852661336083742992473394873798671777757074078793652626734962580874274933037052713780515178954837340784187216728512489864081) (4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321) := by simp only [q11EdgeS005G022082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (587783685301 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1137539499189 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1137539499189 ≤ (38027871413 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G022082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38027871413 : Int) * (66537756621853094476428498614910594091314249145519394375927133026086089748545143958597822347362432717406559139154680397692 : Int) * (75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465 : Int) = (2530289252925318742525763504816468676595935846680456654425392397373747395625652238283131784007316411084400797786554159680543077978796 : Int) * 1137539499189 * 66512962573451979765957770241983857090803018148710830295535087421621602530549139879797044846325337863539336351127423797685 := by decide +kernel
  have hBridge21 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0) = N3.frac (2530289252925318742525763504816468676595935846680456654425392397373747395625652238283131784007316411084400797786554159680543077978796) (75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2530289252925318742525763504816468676595935846680456654425392397373747395625652238283131784007316411084400797786554159680543077978796 : Int) * (75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465 : Int) = (5060578505850637485051527009632937353191871693360913308850784794747494791251304476566263568014632822168801595573108319361086155957592 : Int) * 1 * 75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0)) = N3.frac (5060578505850637485051527009632937353191871693360913308850784794747494791251304476566263568014632822168801595573108319361086155957592) (75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5340283521219262525598040607859954828123753304640196791849785262165024865855105520719872720530279637748190575521542577537439289210382542755379359026970337669 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38027871413 : Int) * (9145852661336083742992473394873798671777757074078793652626734962580874274933037052713780515178954837340784187216728512489864081 : Int) * (5340283521219262525598040607859954828123753304640196791849785262165024865855105520719872720530279637748190575521542577537439289210382542755379359026970337669 : Int) = (347797308967532429355517518087084389253214738126619480452250066843056853540273142226164148124330189238129671932061470235495315738115416453 : Int) * 1137539499189 * 4694591726288692758025695313981443042428595764850177033099315527951837944110113181470335325237252496740203175694424108372163991756073121038482321 := by decide +kernel
  have hBridge31 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) = N3.frac (347797308967532429355517518087084389253214738126619480452250066843056853540273142226164148124330189238129671932061470235495315738115416453) (5340283521219262525598040607859954828123753304640196791849785262165024865855105520719872720530279637748190575521542577537439289210382542755379359026970337669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1137539499189 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (38027871413 : Int) * (38027871413 : Int) * (1293996112215160931657721 : Int) = (1446119004203662616569 : Int) * 1137539499189 * 1137539499189 := by decide +kernel
  have hBridge36 : (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) = N3.frac (1446119004203662616569) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G022082F02LogY ^ 2) = (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogY) := pow_two q11EdgeS005G022082F02LogY
  have hBridge38 : (q11EdgeS005G022082F02LogY ^ 2) = N3.frac (1446119004203662616569) (1293996112215160931657721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1293996112215160931657721 - (1446119004203662616569 : Int) * 1) * (1293996112215160931657721 : Int) = (1292549993210957269041152 : Int) * 1 * 1293996112215160931657721 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2)) = N3.frac (1292549993210957269041152) (1293996112215160931657721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5340283521219262525598040607859954828123753304640196791849785262165024865855105520719872720530279637748190575521542577537439289210382542755379359026970337669 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1293996112215160931657721 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5334315431041116202804964909715297225320072281500780082465879044044656065595078836350400788494062140118748699520868440983694934631342168355936622546442518528 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1292549993210957269041152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (347797308967532429355517518087084389253214738126619480452250066843056853540273142226164148124330189238129671932061470235495315738115416453 : Int) * 1293996112215160931657721 * (5334315431041116202804964909715297225320072281500780082465879044044656065595078836350400788494062140118748699520868440983694934631342168355936622546442518528 : Int) = (347797308967532429355517518087084389253214738126619480452250066843056853540273142226164148124330189238129671932061470235495315738115416453 : Int) * 5340283521219262525598040607859954828123753304640196791849785262165024865855105520719872720530279637748190575521542577537439289210382542755379359026970337669 * (1292549993210957269041152 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2))) = N3.frac (347797308967532429355517518087084389253214738126619480452250066843056853540273142226164148124330189238129671932061470235495315738115416453) (5334315431041116202804964909715297225320072281500780082465879044044656065595078836350400788494062140118748699520868440983694934631342168355936622546442518528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5334315431041116202804964909715297225320072281500780082465879044044656065595078836350400788494062140118748699520868440983694934631342168355936622546442518528 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2667157715520558101402482454857648612660036140750390041232939522022328032797539418175200394247031070059374349760434220491847467315671084177968311273221259264 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (347797308967532429355517518087084389253214738126619480452250066843056853540273142226164148124330189238129671932061470235495315738115416453 : Int) * (2667157715520558101402482454857648612660036140750390041232939522022328032797539418175200394247031070059374349760434220491847467315671084177968311273221259264 : Int) = (347797308967532429355517518087084389253214738126619480452250066843056853540273142226164148124330189238129671932061470235495315738115416453 : Int) * 1 * 5334315431041116202804964909715297225320072281500780082465879044044656065595078836350400788494062140118748699520868440983694934631342168355936622546442518528 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2)))) = N3.frac (347797308967532429355517518087084389253214738126619480452250066843056853540273142226164148124330189238129671932061470235495315738115416453) (2667157715520558101402482454857648612660036140750390041232939522022328032797539418175200394247031070059374349760434220491847467315671084177968311273221259264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G022082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G022082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G022082F02LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G022082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1175567370603 : Int) * 549755813888 - (587783685301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G022082F02LogUp - q11EdgeS005G022082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1175567370602 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (587783685301 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1175567370602 : Int) = (1 : Int) * 1099511627776 * (587783685301 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G022082F02LogUp - q11EdgeS005G022082F02LogDown) / q11EdgeS005G022082F02LogDown) = N3.frac (1) (1175567370602) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2667157715520558101402482454857648612660036140750390041232939522022328032797539418175200394247031070059374349760434220491847467315671084177968311273221259264 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((5060578505850637485051527009632937353191871693360913308850784794747494791251304476566263568014632822168801595573108319361086155957592 : Int) * 2667157715520558101402482454857648612660036140750390041232939522022328032797539418175200394247031070059374349760434220491847467315671084177968311273221259264 - (347797308967532429355517518087084389253214738126619480452250066843056853540273142226164148124330189238129671932061470235495315738115416453 : Int) * 75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465) * (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 : Int) = (9811576070071136623438387166838658392128037326542969041898785900138154908864088229713085799665380907342080329756601392924742473001621479732345292842974334061 : Int) * 75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465 * 2667157715520558101402482454857648612660036140750390041232939522022328032797539418175200394247031070059374349760434220491847467315671084177968311273221259264 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2))))) = N3.frac (9811576070071136623438387166838658392128037326542969041898785900138154908864088229713085799665380907342080329756601392924742473001621479732345292842974334061) (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G022082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((9811576070071136623438387166838658392128037326542969041898785900138154908864088229713085799665380907342080329756601392924742473001621479732345292842974334061 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520) * (13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000 : Int) = (30026673929468608803940916468627350046075668324721916022023080630822941914160871804351899263115580683106704151054054298425287265329618764841735181191307895728895974751059677 : Int) * 146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2))))) + ((q11EdgeS005G022082F02LogK : Rat) * L2.lo)) = N3.frac (30026673929468608803940916468627350046075668324721916022023080630822941914160871804351899263115580683106704151054054298425287265329618764841735181191307895728895974751059677) (13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2667157715520558101402482454857648612660036140750390041232939522022328032797539418175200394247031070059374349760434220491847467315671084177968311273221259264 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((5060578505850637485051527009632937353191871693360913308850784794747494791251304476566263568014632822168801595573108319361086155957592 : Int) * 2667157715520558101402482454857648612660036140750390041232939522022328032797539418175200394247031070059374349760434220491847467315671084177968311273221259264 + (347797308967532429355517518087084389253214738126619480452250066843056853540273142226164148124330189238129671932061470235495315738115416453 : Int) * 75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465) * (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 : Int) = (9811576070071136661696091153267225621234964316122251859752407094066297758611595582449339689095426552220136623432922209119006385528383205636830024035670143891 : Int) * 75661122135381265689908163391989444136894611762734195820363352208368771032864483652019038053451098300251755895862912322342355357577465 * 2667157715520558101402482454857648612660036140750390041232939522022328032797539418175200394247031070059374349760434220491847467315671084177968311273221259264 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2))))) = N3.frac (9811576070071136661696091153267225621234964316122251859752407094066297758611595582449339689095426552220136623432922209119006385528383205636830024035670143891) (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1175567370602 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((9811576070071136661696091153267225621234964316122251859752407094066297758611595582449339689095426552220136623432922209119006385528383205636830024035670143891 : Int) * 1175567370602 + (1 : Int) * 146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520) * (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 : Int) = (9811576070195922087033738853988854717815579647045201480687918242580596826223194910101383886913800342738774178812709401492500039335913122965369773652918645651 : Int) * 146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 * 1175567370602 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2))))) + ((q11EdgeS005G022082F02LogUp - q11EdgeS005G022082F02LogDown) / q11EdgeS005G022082F02LogDown)) = N3.frac (9811576070195922087033738853988854717815579647045201480687918242580596826223194910101383886913800342738774178812709401492500039335913122965369773652918645651) (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G022082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((9811576070195922087033738853988854717815579647045201480687918242580596826223194910101383886913800342738774178812709401492500039335913122965369773652918645651 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520) * (13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000 : Int) = (30026673929480509273152059267071248095660910779780370960899999261963293807982830508491797774302181696232658007913916448152875378546473174022774925846633789176711371189666083 : Int) * 146693674353630695577136535017170673696301987741271452267811673711228041803864667999636021683586708853265589236823882127051610702361909629788257120027169259520 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2))))) + ((q11EdgeS005G022082F02LogUp - q11EdgeS005G022082F02LogDown) / q11EdgeS005G022082F02LogDown)) + ((q11EdgeS005G022082F02LogK : Rat) * L2.hi)) = N3.frac (30026673929480509273152059267071248095660910779780370960899999261963293807982830508491797774302181696232658007913916448152875378546473174022774925846633789176711371189666083) (13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2359910762181 : Int) * 13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000 ≤ (30026673929468608803940916468627350046075668324721916022023080630822941914160871804351899263115580683106704151054054298425287265329618764841735181191307895728895974751059677 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (30026673929468608803940916468627350046075668324721916022023080630822941914160871804351899263115580683106704151054054298425287265329618764841735181191307895728895974751059677 : Int) * 1099511627776 < ((2359910762181 : Int)+1) * 13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2))))) + ((q11EdgeS005G022082F02LogK : Rat) * L2.lo))) = N3.frac (2359910762181) 1099511627776 := root129_rdn_cert (2359910762181 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2359910762183 : Int)-1) * 13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000 < (30026673929480509273152059267071248095660910779780370960899999261963293807982830508491797774302181696232658007913916448152875378546473174022774925846633789176711371189666083 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (30026673929480509273152059267071248095660910779780370960899999261963293807982830508491797774302181696232658007913916448152875378546473174022774925846633789176711371189666083 : Int) * 1099511627776 ≤ (2359910762183 : Int) * 13989798961031980092729238034932200784330557607772011973172347422716907673250643539393999260290785680128630565340412342744027204738799059847665512087552000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2))))) + ((q11EdgeS005G022082F02LogUp - q11EdgeS005G022082F02LogDown) / q11EdgeS005G022082F02LogDown)) + ((q11EdgeS005G022082F02LogK : Rat) * L2.hi))) = N3.frac (2359910762183) 1099511627776 := root129_rup_cert (2359910762183 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G022082F02LogPositive.lo = N3.frac (2359910762181) (1099511627776) := by simp only [q11EdgeS005G022082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G022082F02LogPositive.hi = N3.frac (2359910762183) (1099511627776) := by simp only [q11EdgeS005G022082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2359910762181 : Int) * 1099511627776 = (2359910762181 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2))))) + ((q11EdgeS005G022082F02LogK : Rat) * L2.lo))) = q11EdgeS005G022082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2359910762183 : Int) * 1099511627776 = (2359910762183 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082F02LogY * q11EdgeS005G022082F02LogP6) / ((1 : Rat) - (q11EdgeS005G022082F02LogY ^ 2))))) + ((q11EdgeS005G022082F02LogUp - q11EdgeS005G022082F02LogDown) / q11EdgeS005G022082F02LogDown)) + ((q11EdgeS005G022082F02LogK : Rat) * L2.hi))) = q11EdgeS005G022082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G022082F02LogValue : QI := ⟨((2359910762181 : Rat) / 1099511627776), ((2359910762183 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082F02LogValue_exact : logI q11EdgeS005G022082F02LogArgument = q11EdgeS005G022082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082F02LogArgument q11EdgeS005G022082F02LogK q11EdgeS005G022082F02LogPositive q11EdgeS005G022082F02LogValue q11EdgeS005G022082F02LogK_exact q11EdgeS005G022082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F02LogArgument = N3.frac (27776116585002963420341737449708662207964361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (27776116585002963420341737449708662207964361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F02LogPositive.lo = N3.frac (2359910762181) (1099511627776) := by simp only [q11EdgeS005G022082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082F02LogPositive.hi = N3.frac (2359910762183) (1099511627776) := by simp only [q11EdgeS005G022082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082F02LogValue.lo = N3.frac (2359910762181) (1099511627776) := by simp only [q11EdgeS005G022082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082F02LogValue.hi = N3.frac (2359910762183) (1099511627776) := by simp only [q11EdgeS005G022082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2359910762181 : Int) * 1099511627776 = (2359910762181 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082F02LogPositive.lo = q11EdgeS005G022082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2359910762183 : Int) * 1099511627776 = (2359910762183 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082F02LogPositive.hi = q11EdgeS005G022082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082F02AtanMagnitude : Rat := ((5033395414531470421981 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082F02AtanReduced : Rat := ((1562385095287500000000 : Rat) / 5033395414531470421981)
def q11EdgeS005G022082F02AtanRatio : Rat := ((1216144966618529578019 : Rat) / 21695966753413381687924)
def q11EdgeS005G022082F02AtanDown : Rat := ((61631986583 : Rat) / 1099511627776)
def q11EdgeS005G022082F02AtanUp : Rat := ((7703998323 : Rat) / 137438953472)
def q11EdgeS005G022082F02AtanIndex : Nat := 1
theorem q11EdgeS005G022082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082F02AtanArgument = q11EdgeS005G022082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082F02AtanArgument = N3.frac (5033395414531470421981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1562385095287500000000 ≤ (5033395414531470421981 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G022082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082F02AtanMagnitude = N3.frac (5033395414531470421981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5033395414531470421981 : Int) * 1562385095287500000000 = (5033395414531470421981 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082F02AtanArgument = q11EdgeS005G022082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082F02AtanMagnitude = q11EdgeS005G022082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G022082F02AtanMagnitude = N3.frac (5033395414531470421981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1562385095287500000000 < (5033395414531470421981 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5033395414531470421981 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5033395414531470421981 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1562385095287500000000 * (5033395414531470421981 : Int) = (1562385095287500000000 : Int) * 1 * (5033395414531470421981 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G022082F02AtanMagnitude) = N3.frac (1562385095287500000000) (5033395414531470421981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G022082F02AtanReduced = N3.frac (1562385095287500000000) (5033395414531470421981) := by simp only [q11EdgeS005G022082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (5033395414531470421981 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5033395414531470421981 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1562385095287500000000 : Int) * 5033395414531470421981 = (1562385095287500000000 : Int) * 5033395414531470421981 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G022082F02AtanMagnitude) = q11EdgeS005G022082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G022082F02AtanIndex_exact : atIdx q11EdgeS005G022082F02AtanReduced = q11EdgeS005G022082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G022082F02AtanReduced = N3.frac (1562385095287500000000) (5033395414531470421981) := by simp only [q11EdgeS005G022082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (5033395414531470421981 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 5033395414531470421981 ≤ (1562385095287500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5033395414531470421981 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1562385095287500000000 : Int) * 8 < (3 : Int) * 5033395414531470421981 := by decide +kernel
  have hBridge25 : q11EdgeS005G022082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G022082F02AtanIndex]
theorem q11EdgeS005G022082F02AtanRatio_exact : (q11EdgeS005G022082F02AtanReduced - (q11EdgeS005G022082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082F02AtanReduced * ((q11EdgeS005G022082F02AtanIndex : Rat) / 4)) = q11EdgeS005G022082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G022082F02AtanReduced = N3.frac (1562385095287500000000) (5033395414531470421981) := by simp only [q11EdgeS005G022082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G022082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G022082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G022082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5033395414531470421981 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20133581658125881687924 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1562385095287500000000 : Int) * 4 - (1 : Int) * 5033395414531470421981) * (20133581658125881687924 : Int) = (1216144966618529578019 : Int) * 5033395414531470421981 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082F02AtanReduced - ((q11EdgeS005G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1216144966618529578019) (20133581658125881687924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5033395414531470421981 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5033395414531470421981 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1562385095287500000000 : Int) * (1 : Int) * (5033395414531470421981 : Int) = (390596273821875000000 : Int) * 5033395414531470421981 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F02AtanReduced * ((q11EdgeS005G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (390596273821875000000) (5033395414531470421981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5033395414531470421981 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5033395414531470421981 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 5033395414531470421981 + (390596273821875000000 : Int) * 1) * (5033395414531470421981 : Int) = (5423991688353345421981 : Int) * 1 * 5033395414531470421981 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082F02AtanReduced * ((q11EdgeS005G022082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5423991688353345421981) (5033395414531470421981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20133581658125881687924 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5033395414531470421981 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21695966753413381687924 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5423991688353345421981 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1216144966618529578019 : Int) * 5033395414531470421981 * (21695966753413381687924 : Int) = (1216144966618529578019 : Int) * 20133581658125881687924 * (5423991688353345421981 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082F02AtanReduced - ((q11EdgeS005G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082F02AtanReduced * ((q11EdgeS005G022082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1216144966618529578019) (21695966753413381687924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082F02AtanRatio = N3.frac (1216144966618529578019) (21695966753413381687924) := by simp only [q11EdgeS005G022082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (21695966753413381687924 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (21695966753413381687924 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1216144966618529578019 : Int) * 21695966753413381687924 = (1216144966618529578019 : Int) * 21695966753413381687924 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082F02AtanReduced - ((q11EdgeS005G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082F02AtanReduced * ((q11EdgeS005G022082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082F02AtanDown_exact : rdn q11EdgeS005G022082F02AtanRatio = q11EdgeS005G022082F02AtanDown := by
  have hBridge1 : q11EdgeS005G022082F02AtanRatio = N3.frac (1216144966618529578019) (21695966753413381687924) := by simp only [q11EdgeS005G022082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (21695966753413381687924 : Nat) := by decide +kernel
  have hInt3 : (61631986583 : Int) * 21695966753413381687924 ≤ (1216144966618529578019 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1216144966618529578019 : Int) * 1099511627776 < ((61631986583 : Int)+1) * 21695966753413381687924 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082F02AtanRatio) = N3.frac (61631986583) 1099511627776 := root129_rdn_cert (61631986583 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61631986583 : Int) * 1099511627776 = (61631986583 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082F02AtanRatio) = q11EdgeS005G022082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082F02AtanUp_exact : rup q11EdgeS005G022082F02AtanRatio = q11EdgeS005G022082F02AtanUp := by
  have hBridge1 : q11EdgeS005G022082F02AtanRatio = N3.frac (1216144966618529578019) (21695966753413381687924) := by simp only [q11EdgeS005G022082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (21695966753413381687924 : Nat) := by decide +kernel
  have hInt3 : ((61631986584 : Int)-1) * 21695966753413381687924 < (1216144966618529578019 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1216144966618529578019 : Int) * 1099511627776 ≤ (61631986584 : Int) * 21695966753413381687924 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082F02AtanRatio) = N3.frac (61631986584) 1099511627776 := root129_rup_cert (61631986584 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082F02AtanUp = N3.frac (7703998323) (137438953472) := by simp only [q11EdgeS005G022082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61631986584 : Int) * 137438953472 = (7703998323 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082F02AtanRatio) = q11EdgeS005G022082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082F02AtanH0 : Rat := ((8938142303905710857755404681430933074124742922691618580439765606908347563734113482988044778972786622289483813380400195479893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G022082F02AtanH1 : Rat := ((2462424458740203229014151360165760497410267429448597195150418296621094381240014055940177985156822523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G022082F02AtanH2 : Rat := ((1221683713535240121166337535597578252318752039146841932785774416351579045813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G022082F02AtanH3 : Rat := ((144335978869881231436900428367065991195059935609119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G022082F02AtanH4 : Rat := ((13263997499829417093624935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G022082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082F02AtanP1 : Rat := ((3798501770167092015889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G022082F02AtanP2 : Rat := ((14428615697962531536242388988833849828460321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G022082F02AtanP3 : Rat := ((54807122269771367917557763867494365649598269972386301880938040369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G022082F02AtanP4 : Rat := ((208184950959490791075295383280397220107248906914787868751190359147113602757561471423041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G022082F02AtanP5 : Rat := ((790790904741775011331783637721119682458921039990778823264207885361685056543947252684680152880482986212698449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G022082F02AtanP6 : Rat := ((3003820651493668619905539560776225426846857072427510812851546449744665524290587492089249910372751695595809267253001107173873656161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G022082F02AtanH6_exact : hsum (-q11EdgeS005G022082F02AtanDown ^ 2) 6 0 = q11EdgeS005G022082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge8 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (-3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082F02AtanH5_exact : hsum (-q11EdgeS005G022082F02AtanDown ^ 2) 5 1 = q11EdgeS005G022082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge8 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (-3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3798501770167092015889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH6)) = q11EdgeS005G022082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F02AtanDown ^ 2) 5 0 q11EdgeS005G022082F02AtanH6 q11EdgeS005G022082F02AtanH5 q11EdgeS005G022082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_37a014d3126f0b3c : q11EdgeS005G022082F02AtanH4 = N3.frac (13263997499829417093624935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanH4_exact : hsum (-q11EdgeS005G022082F02AtanDown ^ 2) 4 2 = q11EdgeS005G022082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge8 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (-3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F02AtanH4 = N3.frac (13263997499829417093624935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_37a014d3126f0b3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3798501770167092015889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3798501770167092015889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH5) = N3.frac (-3798501770167092015889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3798501770167092015889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13263997499829417093624935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH5)) = N3.frac (13263997499829417093624935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13263997499829417093624935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13263997499829417093624935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH5)) = q11EdgeS005G022082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F02AtanDown ^ 2) 4 1 q11EdgeS005G022082F02AtanH5 q11EdgeS005G022082F02AtanH4 q11EdgeS005G022082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_72a24d6c5553ee25 : q11EdgeS005G022082F02AtanH3 = N3.frac (144335978869881231436900428367065991195059935609119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanH3_exact : hsum (-q11EdgeS005G022082F02AtanDown ^ 2) 3 3 = q11EdgeS005G022082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge8 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (-3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F02AtanH3 = N3.frac (144335978869881231436900428367065991195059935609119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72a24d6c5553ee25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F02AtanH4 = N3.frac (13263997499829417093624935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_37a014d3126f0b3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3798501770167092015889 : Int) * (13263997499829417093624935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-50383317982593923609195724549432535839626592215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH4) = N3.frac (-50383317982593923609195724549432535839626592215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-50383317982593923609195724549432535839626592215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144335978869881231436900428367065991195059935609119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH4)) = N3.frac (144335978869881231436900428367065991195059935609119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144335978869881231436900428367065991195059935609119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144335978869881231436900428367065991195059935609119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH4)) = q11EdgeS005G022082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F02AtanDown ^ 2) 3 2 q11EdgeS005G022082F02AtanH4 q11EdgeS005G022082F02AtanH3 q11EdgeS005G022082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_98816e8c24910a42 : q11EdgeS005G022082F02AtanH2 = N3.frac (1221683713535240121166337535597578252318752039146841932785774416351579045813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanH2_exact : hsum (-q11EdgeS005G022082F02AtanDown ^ 2) 2 4 = q11EdgeS005G022082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge8 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (-3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F02AtanH2 = N3.frac (1221683713535240121166337535597578252318752039146841932785774416351579045813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_98816e8c24910a42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F02AtanH3 = N3.frac (144335978869881231436900428367065991195059935609119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72a24d6c5553ee25
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3798501770167092015889 : Int) * (144335978869881231436900428367065991195059935609119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-548260471236043846977526483452855829938860277592401038499736228841291791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH3) = N3.frac (-548260471236043846977526483452855829938860277592401038499736228841291791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-548260471236043846977526483452855829938860277592401038499736228841291791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221683713535240121166337535597578252318752039146841932785774416351579045813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH3)) = N3.frac (1221683713535240121166337535597578252318752039146841932785774416351579045813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221683713535240121166337535597578252318752039146841932785774416351579045813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221683713535240121166337535597578252318752039146841932785774416351579045813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH3)) = q11EdgeS005G022082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F02AtanDown ^ 2) 2 3 q11EdgeS005G022082F02AtanH3 q11EdgeS005G022082F02AtanH2 q11EdgeS005G022082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5291cd61f228c7a : q11EdgeS005G022082F02AtanH1 = N3.frac (2462424458740203229014151360165760497410267429448597195150418296621094381240014055940177985156822523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanH1_exact : hsum (-q11EdgeS005G022082F02AtanDown ^ 2) 1 5 = q11EdgeS005G022082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge8 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (-3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F02AtanH1 = N3.frac (2462424458740203229014151360165760497410267429448597195150418296621094381240014055940177985156822523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5291cd61f228c7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F02AtanH2 = N3.frac (1221683713535240121166337535597578252318752039146841932785774416351579045813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_98816e8c24910a42
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3798501770167092015889 : Int) * (1221683713535240121166337535597578252318752039146841932785774416351579045813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4640567748447916152098710460072194955856293873336754138414760413569402036625779336343225254922757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH2) = N3.frac (-4640567748447916152098710460072194955856293873336754138414760413569402036625779336343225254922757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4640567748447916152098710460072194955856293873336754138414760413569402036625779336343225254922757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462424458740203229014151360165760497410267429448597195150418296621094381240014055940177985156822523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH2)) = N3.frac (2462424458740203229014151360165760497410267429448597195150418296621094381240014055940177985156822523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462424458740203229014151360165760497410267429448597195150418296621094381240014055940177985156822523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462424458740203229014151360165760497410267429448597195150418296621094381240014055940177985156822523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH2)) = q11EdgeS005G022082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F02AtanDown ^ 2) 1 4 q11EdgeS005G022082F02AtanH2 q11EdgeS005G022082F02AtanH1 q11EdgeS005G022082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b3df21c0c456846 : q11EdgeS005G022082F02AtanH0 = N3.frac (8938142303905710857755404681430933074124742922691618580439765606908347563734113482988044778972786622289483813380400195479893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanH0_exact : hsum (-q11EdgeS005G022082F02AtanDown ^ 2) 0 6 = q11EdgeS005G022082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge8 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (-3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F02AtanH0 = N3.frac (8938142303905710857755404681430933074124742922691618580439765606908347563734113482988044778972786622289483813380400195479893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b3df21c0c456846
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F02AtanH1 = N3.frac (2462424458740203229014151360165760497410267429448597195150418296621094381240014055940177985156822523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5291cd61f228c7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3798501770167092015889 : Int) * (2462424458740203229014151360165760497410267429448597195150418296621094381240014055940177985156822523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9353523665427405402355249559503070427687649461640891518469063504996446554241256403676370142890963635920677505169869067947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH1) = N3.frac (-9353523665427405402355249559503070427687649461640891518469063504996446554241256403676370142890963635920677505169869067947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9353523665427405402355249559503070427687649461640891518469063504996446554241256403676370142890963635920677505169869067947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938142303905710857755404681430933074124742922691618580439765606908347563734113482988044778972786622289483813380400195479893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH1)) = N3.frac (8938142303905710857755404681430933074124742922691618580439765606908347563734113482988044778972786622289483813380400195479893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938142303905710857755404681430933074124742922691618580439765606908347563734113482988044778972786622289483813380400195479893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938142303905710857755404681430933074124742922691618580439765606908347563734113482988044778972786622289483813380400195479893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082F02AtanDown ^ 2)) * q11EdgeS005G022082F02AtanH1)) = q11EdgeS005G022082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F02AtanDown ^ 2) 0 5 q11EdgeS005G022082F02AtanH1 q11EdgeS005G022082F02AtanH0 q11EdgeS005G022082F02AtanH1_exact hBridge33
theorem q11EdgeS005G022082F02AtanP0_exact : (q11EdgeS005G022082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G022082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ae2d36bd59c7b253 : q11EdgeS005G022082F02AtanP1 = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanP1_exact : (q11EdgeS005G022082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G022082F02AtanP1 = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae2d36bd59c7b253
  have hBridge2 : q11EdgeS005G022082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge10 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3798501770167092015889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F02AtanP0 * (q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3798501770167092015889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3798501770167092015889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F02AtanP0 * (q11EdgeS005G022082F02AtanDown ^ 2)) = q11EdgeS005G022082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02AtanDown ^ 2) 0 q11EdgeS005G022082F02AtanP0 q11EdgeS005G022082F02AtanP1 q11EdgeS005G022082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a28d0437a86092d8 : q11EdgeS005G022082F02AtanP2 = N3.frac (14428615697962531536242388988833849828460321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanP2_exact : (q11EdgeS005G022082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G022082F02AtanP2 = N3.frac (14428615697962531536242388988833849828460321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a28d0437a86092d8
  have hBridge2 : q11EdgeS005G022082F02AtanP1 = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae2d36bd59c7b253
  have hBridge3 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge10 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3798501770167092015889 : Int) * (3798501770167092015889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14428615697962531536242388988833849828460321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F02AtanP1 * (q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (14428615697962531536242388988833849828460321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14428615697962531536242388988833849828460321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14428615697962531536242388988833849828460321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F02AtanP1 * (q11EdgeS005G022082F02AtanDown ^ 2)) = q11EdgeS005G022082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02AtanDown ^ 2) 1 q11EdgeS005G022082F02AtanP1 q11EdgeS005G022082F02AtanP2 q11EdgeS005G022082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_de2d5731b5b3cb4b : q11EdgeS005G022082F02AtanP3 = N3.frac (54807122269771367917557763867494365649598269972386301880938040369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanP3_exact : (q11EdgeS005G022082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G022082F02AtanP3 = N3.frac (54807122269771367917557763867494365649598269972386301880938040369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de2d5731b5b3cb4b
  have hBridge2 : q11EdgeS005G022082F02AtanP2 = N3.frac (14428615697962531536242388988833849828460321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a28d0437a86092d8
  have hBridge3 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge10 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14428615697962531536242388988833849828460321 : Int) * (3798501770167092015889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (54807122269771367917557763867494365649598269972386301880938040369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F02AtanP2 * (q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (54807122269771367917557763867494365649598269972386301880938040369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54807122269771367917557763867494365649598269972386301880938040369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (54807122269771367917557763867494365649598269972386301880938040369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F02AtanP2 * (q11EdgeS005G022082F02AtanDown ^ 2)) = q11EdgeS005G022082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02AtanDown ^ 2) 2 q11EdgeS005G022082F02AtanP2 q11EdgeS005G022082F02AtanP3 q11EdgeS005G022082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a5f8e9935e22c4f0 : q11EdgeS005G022082F02AtanP4 = N3.frac (208184950959490791075295383280397220107248906914787868751190359147113602757561471423041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanP4_exact : (q11EdgeS005G022082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G022082F02AtanP4 = N3.frac (208184950959490791075295383280397220107248906914787868751190359147113602757561471423041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5f8e9935e22c4f0
  have hBridge2 : q11EdgeS005G022082F02AtanP3 = N3.frac (54807122269771367917557763867494365649598269972386301880938040369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de2d5731b5b3cb4b
  have hBridge3 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge10 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54807122269771367917557763867494365649598269972386301880938040369 : Int) * (3798501770167092015889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (208184950959490791075295383280397220107248906914787868751190359147113602757561471423041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F02AtanP3 * (q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (208184950959490791075295383280397220107248906914787868751190359147113602757561471423041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208184950959490791075295383280397220107248906914787868751190359147113602757561471423041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (208184950959490791075295383280397220107248906914787868751190359147113602757561471423041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F02AtanP3 * (q11EdgeS005G022082F02AtanDown ^ 2)) = q11EdgeS005G022082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02AtanDown ^ 2) 3 q11EdgeS005G022082F02AtanP3 q11EdgeS005G022082F02AtanP4 q11EdgeS005G022082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_54e697e2521d1672 : q11EdgeS005G022082F02AtanP5 = N3.frac (790790904741775011331783637721119682458921039990778823264207885361685056543947252684680152880482986212698449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanP5_exact : (q11EdgeS005G022082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G022082F02AtanP5 = N3.frac (790790904741775011331783637721119682458921039990778823264207885361685056543947252684680152880482986212698449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54e697e2521d1672
  have hBridge2 : q11EdgeS005G022082F02AtanP4 = N3.frac (208184950959490791075295383280397220107248906914787868751190359147113602757561471423041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5f8e9935e22c4f0
  have hBridge3 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge10 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208184950959490791075295383280397220107248906914787868751190359147113602757561471423041 : Int) * (3798501770167092015889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (790790904741775011331783637721119682458921039990778823264207885361685056543947252684680152880482986212698449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F02AtanP4 * (q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (790790904741775011331783637721119682458921039990778823264207885361685056543947252684680152880482986212698449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (790790904741775011331783637721119682458921039990778823264207885361685056543947252684680152880482986212698449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (790790904741775011331783637721119682458921039990778823264207885361685056543947252684680152880482986212698449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F02AtanP4 * (q11EdgeS005G022082F02AtanDown ^ 2)) = q11EdgeS005G022082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02AtanDown ^ 2) 4 q11EdgeS005G022082F02AtanP4 q11EdgeS005G022082F02AtanP5 q11EdgeS005G022082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5dbd5e0c786e8da5 : q11EdgeS005G022082F02AtanP6 = N3.frac (3003820651493668619905539560776225426846857072427510812851546449744665524290587492089249910372751695595809267253001107173873656161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanP6_exact : (q11EdgeS005G022082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G022082F02AtanP6 = N3.frac (3003820651493668619905539560776225426846857072427510812851546449744665524290587492089249910372751695595809267253001107173873656161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5dbd5e0c786e8da5
  have hBridge2 : q11EdgeS005G022082F02AtanP5 = N3.frac (790790904741775011331783637721119682458921039990778823264207885361685056543947252684680152880482986212698449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54e697e2521d1672
  have hBridge3 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61631986583 : Int) * (61631986583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3798501770167092015889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F02AtanDown ^ 2) = (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanDown) := pow_two q11EdgeS005G022082F02AtanDown
  have hBridge10 : (q11EdgeS005G022082F02AtanDown ^ 2) = N3.frac (3798501770167092015889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (790790904741775011331783637721119682458921039990778823264207885361685056543947252684680152880482986212698449 : Int) * (3798501770167092015889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3003820651493668619905539560776225426846857072427510812851546449744665524290587492089249910372751695595809267253001107173873656161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F02AtanP5 * (q11EdgeS005G022082F02AtanDown ^ 2)) = N3.frac (3003820651493668619905539560776225426846857072427510812851546449744665524290587492089249910372751695595809267253001107173873656161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3003820651493668619905539560776225426846857072427510812851546449744665524290587492089249910372751695595809267253001107173873656161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3003820651493668619905539560776225426846857072427510812851546449744665524290587492089249910372751695595809267253001107173873656161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F02AtanP5 * (q11EdgeS005G022082F02AtanDown ^ 2)) = q11EdgeS005G022082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F02AtanDown ^ 2) 5 q11EdgeS005G022082F02AtanP5 q11EdgeS005G022082F02AtanP6 q11EdgeS005G022082F02AtanP5_exact hBridge19
def q11EdgeS005G022082F02AtanSeries : QI := ⟨((8657578473778974666149995886187327866381158567339340972078022229836567172858786499049646794283026961506905738548668833730613973739310799929927500390319823352977 : Rat) / (45045 * 2 ^ 520)), ((8657578473919595112559818004080907723458934437934533884980341424474087106339879265973833063119378065951025698757341507880297201090332995496981778039659169221487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G022082F02AtanShifted : QI := ⟨((4437858469683962860667188763340267064462589504202349665357715377091899272969304829365528905254643579405272856475538983408916225778755641200071219776708394128099130793012659649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4437858469697373471506941621358585543207967578093971662272981500647318729989803712941273444661658285188352066682740740322924894649457569416751406773052634515924848442889566783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G022082F02AtanPositive : QI := ⟨((18723514508763123458466027006506812913721465235837954895614800826025298424194897939667332503038229066298324759315112354087304320810274525990352365205562309627560071289256445377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18723514508776534069379504804491472247734215374676376494435866270062722807936534253081022215874768054743762420176724287380743835024239425906337647862461253780429380701765073471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G022082F02AtanValue : QI := ⟨((698092189855 : Rat) / 549755813888), ((21815380933 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_25ba0973d43b0b7e : q11EdgeS005G022082F02AtanSeries.lo = N3.frac (8657578473778974666149995886187327866381158567339340972078022229836567172858786499049646794283026961506905738548668833730613973739310799929927500390319823352977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebb1aa8b4e561197 : q11EdgeS005G022082F02AtanSeries.hi = N3.frac (8657578473919595112559818004080907723458934437934533884980341424474087106339879265973833063119378065951025698757341507880297201090332995496981778039659169221487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanSeries_exact : atser q11EdgeS005G022082F02AtanRatio = q11EdgeS005G022082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082F02AtanRatio q11EdgeS005G022082F02AtanDown q11EdgeS005G022082F02AtanUp q11EdgeS005G022082F02AtanH0 q11EdgeS005G022082F02AtanP6 q11EdgeS005G022082F02AtanSeries
    q11EdgeS005G022082F02AtanDown_exact q11EdgeS005G022082F02AtanUp_exact q11EdgeS005G022082F02AtanH0_exact q11EdgeS005G022082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F02AtanDown = N3.frac (61631986583) (1099511627776) := by simp only [q11EdgeS005G022082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082F02AtanUp = N3.frac (7703998323) (137438953472) := by simp only [q11EdgeS005G022082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082F02AtanH0 = N3.frac (8938142303905710857755404681430933074124742922691618580439765606908347563734113482988044778972786622289483813380400195479893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b3df21c0c456846
  have hBridge7 : q11EdgeS005G022082F02AtanP6 = N3.frac (3003820651493668619905539560776225426846857072427510812851546449744665524290587492089249910372751695595809267253001107173873656161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5dbd5e0c786e8da5
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61631986583 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G022082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (61631986583 : Int) * (8938142303905710857755404681430933074124742922691618580439765606908347563734113482988044778972786622289483813380400195479893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (550875466551261480082258522821686656465627100279654042596217140124640129158761619562918574567053985627067355128256500722987342622275619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanH0) = N3.frac (550875466551261480082258522821686656465627100279654042596217140124640129158761619562918574567053985627067355128256500722987342622275619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61631986583 : Int) * (3003820651493668619905539560776225426846857072427510812851546449744665524290587492089249910372751695595809267253001107173873656161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (185131434090596103291466340937136038572808943083571005657753934761464509368900148905632269114627385031751416950364025503824326224651907287863 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanP6) = N3.frac (185131434090596103291466340937136038572808943083571005657753934761464509368900148905632269114627385031751416950364025503824326224651907287863) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (185131434090596103291466340937136038572808943083571005657753934761464509368900148905632269114627385031751416950364025503824326224651907287863 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (185131434090596103291466340937136038572808943083571005657753934761464509368900148905632269114627385031751416950364025503824326224651907287863 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanP6) / (13 : Rat)) = N3.frac (185131434090596103291466340937136038572808943083571005657753934761464509368900148905632269114627385031751416950364025503824326224651907287863) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((550875466551261480082258522821686656465627100279654042596217140124640129158761619562918574567053985627067355128256500722987342622275619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (185131434090596103291466340937136038572808943083571005657753934761464509368900148905632269114627385031751416950364025503824326224651907287863 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8657578473778974666149995886187327866381158567339340972078022229836567172858786499049646794283026961506905738548668833730613973739310799929927500390319823352977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanH0) - ((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanP6) / (13 : Rat))) = N3.frac (8657578473778974666149995886187327866381158567339340972078022229836567172858786499049646794283026961506905738548668833730613973739310799929927500390319823352977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((550875466551261480082258522821686656465627100279654042596217140124640129158761619562918574567053985627067355128256500722987342622275619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (185131434090596103291466340937136038572808943083571005657753934761464509368900148905632269114627385031751416950364025503824326224651907287863 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8657578473778975949110834134018323676242901261692088281643997798983636381093554395998696720761058877538530702916447103767933439762007541432508237228037328243567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanH0) + ((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanP6) / (13 : Rat))) = N3.frac (8657578473778975949110834134018323676242901261692088281643997798983636381093554395998696720761058877538530702916447103767933439762007541432508237228037328243567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((7703998323 : Int) * 1099511627776 - (61631986583 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082F02AtanUp - q11EdgeS005G022082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8657578473778975949110834134018323676242901261692088281643997798983636381093554395998696720761058877538530702916447103767933439762007541432508237228037328243567 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8657578473919595112559818004080907723458934437934533884980341424474087106339879265973833063119378065951025698757341507880297201090332995496981778039659169221487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanH0) + ((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G022082F02AtanUp - q11EdgeS005G022082F02AtanDown)) = N3.frac (8657578473919595112559818004080907723458934437934533884980341424474087106339879265973833063119378065951025698757341507880297201090332995496981778039659169221487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G022082F02AtanSeries.lo = N3.frac (8657578473778974666149995886187327866381158567339340972078022229836567172858786499049646794283026961506905738548668833730613973739310799929927500390319823352977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25ba0973d43b0b7e
  have hBridge52 : q11EdgeS005G022082F02AtanSeries.hi = N3.frac (8657578473919595112559818004080907723458934437934533884980341424474087106339879265973833063119378065951025698757341507880297201090332995496981778039659169221487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebb1aa8b4e561197
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8657578473778974666149995886187327866381158567339340972078022229836567172858786499049646794283026961506905738548668833730613973739310799929927500390319823352977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8657578473778974666149995886187327866381158567339340972078022229836567172858786499049646794283026961506905738548668833730613973739310799929927500390319823352977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanH0) - ((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanP6) / (13 : Rat))) = q11EdgeS005G022082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8657578473919595112559818004080907723458934437934533884980341424474087106339879265973833063119378065951025698757341507880297201090332995496981778039659169221487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8657578473919595112559818004080907723458934437934533884980341424474087106339879265973833063119378065951025698757341507880297201090332995496981778039659169221487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanH0) + ((q11EdgeS005G022082F02AtanDown * q11EdgeS005G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G022082F02AtanUp - q11EdgeS005G022082F02AtanDown)) = q11EdgeS005G022082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c51e1739a87269fc : q11EdgeS005G022082F02AtanShifted.lo = N3.frac (4437858469683962860667188763340267064462589504202349665357715377091899272969304829365528905254643579405272856475538983408916225778755641200071219776708394128099130793012659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32cbe6edf4821026 : q11EdgeS005G022082F02AtanShifted.hi = N3.frac (4437858469697373471506941621358585543207967578093971662272981500647318729989803712941273444661658285188352066682740740322924894649457569416751406773052634515924848442889566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanShifted_exact : atanS q11EdgeS005G022082F02AtanReduced = q11EdgeS005G022082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082F02AtanReduced q11EdgeS005G022082F02AtanRatio q11EdgeS005G022082F02AtanIndex q11EdgeS005G022082F02AtanSeries q11EdgeS005G022082F02AtanShifted
    q11EdgeS005G022082F02AtanIndex_exact q11EdgeS005G022082F02AtanRatio_exact q11EdgeS005G022082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082F02AtanSeries.lo = N3.frac (8657578473778974666149995886187327866381158567339340972078022229836567172858786499049646794283026961506905738548668833730613973739310799929927500390319823352977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25ba0973d43b0b7e
  have hBridge9 : q11EdgeS005G022082F02AtanSeries.hi = N3.frac (8657578473919595112559818004080907723458934437934533884980341424474087106339879265973833063119378065951025698757341507880297201090332995496981778039659169221487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebb1aa8b4e561197
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8657578473778974666149995886187327866381158567339340972078022229836567172858786499049646794283026961506905738548668833730613973739310799929927500390319823352977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4437858469683962860667188763340267064462589504202349665357715377091899272969304829365528905254643579405272856475538983408916225778755641200071219776708394128099130793012659649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G022082F02AtanSeries.lo) = N3.frac (4437858469683962860667188763340267064462589504202349665357715377091899272969304829365528905254643579405272856475538983408916225778755641200071219776708394128099130793012659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8657578473919595112559818004080907723458934437934533884980341424474087106339879265973833063119378065951025698757341507880297201090332995496981778039659169221487 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4437858469697373471506941621358585543207967578093971662272981500647318729989803712941273444661658285188352066682740740322924894649457569416751406773052634515924848442889566783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G022082F02AtanSeries.hi) = N3.frac (4437858469697373471506941621358585543207967578093971662272981500647318729989803712941273444661658285188352066682740740322924894649457569416751406773052634515924848442889566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082F02AtanShifted.lo = N3.frac (4437858469683962860667188763340267064462589504202349665357715377091899272969304829365528905254643579405272856475538983408916225778755641200071219776708394128099130793012659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c51e1739a87269fc
  have hBridge21 : q11EdgeS005G022082F02AtanShifted.hi = N3.frac (4437858469697373471506941621358585543207967578093971662272981500647318729989803712941273444661658285188352066682740740322924894649457569416751406773052634515924848442889566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32cbe6edf4821026
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4437858469683962860667188763340267064462589504202349665357715377091899272969304829365528905254643579405272856475538983408916225778755641200071219776708394128099130793012659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4437858469683962860667188763340267064462589504202349665357715377091899272969304829365528905254643579405272856475538983408916225778755641200071219776708394128099130793012659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G022082F02AtanSeries.lo) = q11EdgeS005G022082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4437858469697373471506941621358585543207967578093971662272981500647318729989803712941273444661658285188352066682740740322924894649457569416751406773052634515924848442889566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4437858469697373471506941621358585543207967578093971662272981500647318729989803712941273444661658285188352066682740740322924894649457569416751406773052634515924848442889566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G022082F02AtanSeries.hi) = q11EdgeS005G022082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a1a021feac7753a0 : q11EdgeS005G022082F02AtanPositive.lo = N3.frac (18723514508763123458466027006506812913721465235837954895614800826025298424194897939667332503038229066298324759315112354087304320810274525990352365205562309627560071289256445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02026e496c2477aa : q11EdgeS005G022082F02AtanPositive.hi = N3.frac (18723514508776534069379504804491472247734215374676376494435866270062722807936534253081022215874768054743762420176724287380743835024239425906337647862461253780429380701765073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F02AtanPositive_exact : atanP q11EdgeS005G022082F02AtanMagnitude = q11EdgeS005G022082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082F02AtanMagnitude q11EdgeS005G022082F02AtanReduced q11EdgeS005G022082F02AtanShifted q11EdgeS005G022082F02AtanPositive
    q11EdgeS005G022082F02AtanReduced_exact q11EdgeS005G022082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F02AtanMagnitude = N3.frac (5033395414531470421981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1562385095287500000000 < (5033395414531470421981 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G022082F02AtanShifted.lo = N3.frac (4437858469683962860667188763340267064462589504202349665357715377091899272969304829365528905254643579405272856475538983408916225778755641200071219776708394128099130793012659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c51e1739a87269fc
  have hBridge24 : q11EdgeS005G022082F02AtanShifted.hi = N3.frac (4437858469697373471506941621358585543207967578093971662272981500647318729989803712941273444661658285188352066682740740322924894649457569416751406773052634515924848442889566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32cbe6edf4821026
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4437858469697373471506941621358585543207967578093971662272981500647318729989803712941273444661658285188352066682740740322924894649457569416751406773052634515924848442889566783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18723514508763123458466027006506812913721465235837954895614800826025298424194897939667332503038229066298324759315112354087304320810274525990352365205562309627560071289256445377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082F02AtanShifted.hi) = N3.frac (18723514508763123458466027006506812913721465235837954895614800826025298424194897939667332503038229066298324759315112354087304320810274525990352365205562309627560071289256445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4437858469683962860667188763340267064462589504202349665357715377091899272969304829365528905254643579405272856475538983408916225778755641200071219776708394128099130793012659649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18723514508776534069379504804491472247734215374676376494435866270062722807936534253081022215874768054743762420176724287380743835024239425906337647862461253780429380701765073471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082F02AtanShifted.lo) = N3.frac (18723514508776534069379504804491472247734215374676376494435866270062722807936534253081022215874768054743762420176724287380743835024239425906337647862461253780429380701765073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G022082F02AtanPositive.lo = N3.frac (18723514508763123458466027006506812913721465235837954895614800826025298424194897939667332503038229066298324759315112354087304320810274525990352365205562309627560071289256445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1a021feac7753a0
  have hBridge46 : q11EdgeS005G022082F02AtanPositive.hi = N3.frac (18723514508776534069379504804491472247734215374676376494435866270062722807936534253081022215874768054743762420176724287380743835024239425906337647862461253780429380701765073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02026e496c2477aa
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18723514508763123458466027006506812913721465235837954895614800826025298424194897939667332503038229066298324759315112354087304320810274525990352365205562309627560071289256445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18723514508763123458466027006506812913721465235837954895614800826025298424194897939667332503038229066298324759315112354087304320810274525990352365205562309627560071289256445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082F02AtanShifted.hi) = q11EdgeS005G022082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18723514508776534069379504804491472247734215374676376494435866270062722807936534253081022215874768054743762420176724287380743835024239425906337647862461253780429380701765073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18723514508776534069379504804491472247734215374676376494435866270062722807936534253081022215874768054743762420176724287380743835024239425906337647862461253780429380701765073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082F02AtanShifted.lo) = q11EdgeS005G022082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G022082F02AtanValue_exact : atanI q11EdgeS005G022082F02AtanArgument = q11EdgeS005G022082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082F02AtanArgument q11EdgeS005G022082F02AtanMagnitude q11EdgeS005G022082F02AtanPositive q11EdgeS005G022082F02AtanValue
    q11EdgeS005G022082F02AtanMagnitude_exact q11EdgeS005G022082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F02AtanArgument = N3.frac (5033395414531470421981) (1562385095287500000000) := by simp only [q11EdgeS005G022082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562385095287500000000 ≤ (5033395414531470421981 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G022082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F02AtanPositive.lo = N3.frac (18723514508763123458466027006506812913721465235837954895614800826025298424194897939667332503038229066298324759315112354087304320810274525990352365205562309627560071289256445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1a021feac7753a0
  have hBridge10 : q11EdgeS005G022082F02AtanPositive.hi = N3.frac (18723514508776534069379504804491472247734215374676376494435866270062722807936534253081022215874768054743762420176724287380743835024239425906337647862461253780429380701765073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02026e496c2477aa
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1396184379710 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18723514508763123458466027006506812913721465235837954895614800826025298424194897939667332503038229066298324759315112354087304320810274525990352365205562309627560071289256445377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5175832238681542014035143095114063546476152377244495710079697404953178052289241826532569396557997251531769477745336015226697193041398294892462766511545974472957197164899991552 rfl
  have hInt13 : (18723514508763123458466027006506812913721465235837954895614800826025298424194897939667332503038229066298324759315112354087304320810274525990352365205562309627560071289256445377 : Int) * 1099511627776 < ((1396184379710 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9569155754586629039439269894245856834683711719156489634147788562635856633615614705939120734324038024354399590907258324634321939069542458116255586014798217527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G022082F02AtanPositive.lo) = N3.frac (1396184379710) 1099511627776 := root129_rdn_cert (1396184379710 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1396184379712 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18723514508776534069379504804491472247734215374676376494435866270062722807936534253081022215874768054743762420176724287380743835024239425906337647862461253780429380701765073471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5175966880361934919909606722945130257919218251149619298064929067644355753662064737149864661407580230330383855788750610560914318484361318830164615842253555613317128443444330495 rfl
  have hInt17 : (18723514508776534069379504804491472247734215374676376494435866270062722807936534253081022215874768054743762420176724287380743835024239425906337647862461253780429380701765073471 : Int) * 1099511627776 ≤ (1396184379712 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9569021112906236133564806266414790123240645845251366046162556899944678932242791795321825469474455045555785212863843729300104813626579434178553736684090636386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G022082F02AtanPositive.hi) = N3.frac (1396184379712) 1099511627776 := root129_rup_cert (1396184379712 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G022082F02AtanValue.lo = N3.frac (698092189855) (549755813888) := by simp only [q11EdgeS005G022082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G022082F02AtanValue.hi = N3.frac (21815380933) (17179869184) := by simp only [q11EdgeS005G022082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1396184379710 : Int) * 549755813888 = (698092189855 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G022082F02AtanPositive.lo) = q11EdgeS005G022082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1396184379712 : Int) * 17179869184 = (21815380933 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G022082F02AtanPositive.hi) = q11EdgeS005G022082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G022082F02 : EV := ⟨⟨((1435189023941 : Rat) / 1099511627776), ((717594511973 : Rat) / 549755813888)⟩, ⟨((2359910762181 : Rat) / 2199023255552), ((2359910762183 : Rat) / 2199023255552)⟩, ⟨((698092189855 : Rat) / 549755813888), ((21815380933 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS005G022082F02AtU_exact : edge q11EdgeS005G022082F02U q11EdgeS005G022082Y = q11EdgeS005G022082F02 := by
  refine q11Edge082_exact q11EdgeS005G022082F02U q11EdgeS005G022082Y q11EdgeS005G022082F02LogArgument q11EdgeS005G022082F02AtanArgument q11EdgeS005G022082F02LogValue q11EdgeS005G022082F02AtanValue q11EdgeS005G022082F02
    q11EdgeS005G022082F02LogArgument_exact q11EdgeS005G022082F02AtanArgument_exact q11EdgeS005G022082F02LogValue_exact q11EdgeS005G022082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F02U = N3.frac (5033395414531470421981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1802050350894318845000 ≤ (5033395414531470421981 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G022082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082F02LogValue.lo = N3.frac (2359910762181) (1099511627776) := by simp only [q11EdgeS005G022082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082F02LogValue.hi = N3.frac (2359910762183) (1099511627776) := by simp only [q11EdgeS005G022082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2359910762181 : Int) * (2199023255552 : Int) = (2359910762181 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.lo) = N3.frac (2359910762181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2359910762183 : Int) * (2199023255552 : Int) = (2359910762183 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.hi) = N3.frac (2359910762183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082F02AtanValue.lo = N3.frac (698092189855) (549755813888) := by simp only [q11EdgeS005G022082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082F02AtanValue.hi = N3.frac (21815380933) (17179869184) := by simp only [q11EdgeS005G022082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2359910762181 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (160887506629 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.lo) - (1 : Rat)) = N3.frac (160887506629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5033395414531470421981 : Int) * (160887506629 : Int) * (3962750629292248981233404477440000 : Int) = (809810438121810150445585564812049 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.lo) - (1 : Rat))) = N3.frac (809810438121810150445585564812049) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (698092189855 : Int) * (6191797858269139033177194496 : Int) = (6816805203537898223801953125 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082F02AtanValue.lo) = N3.frac (6816805203537898223801953125) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((809810438121810150445585564812049 : Int) * 6191797858269139033177194496 + (6816805203537898223801953125 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (5172565768386065013678835564812049 : Int) * 3962750629292248981233404477440000 * 6191797858269139033177194496 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F02AtanValue.lo)) = N3.frac (5172565768386065013678835564812049) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2359910762183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (160887506631 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.hi) - (1 : Rat)) = N3.frac (160887506631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (5033395414531470421981 : Int) * (160887506631 : Int) * (3962750629292248981233404477440000 : Int) = (809810438131876941274648505656011 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.hi) - (1 : Rat))) = N3.frac (809810438131876941274648505656011) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (193493683070910594786787328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (21815380933 : Int) * (193493683070910594786787328 : Int) = (213025162610864472832734375 : Int) * 360410070178863769 * 17179869184 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082F02AtanValue.hi) = N3.frac (213025162610864472832734375) (193493683070910594786787328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (193493683070910594786787328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((809810438131876941274648505656011 : Int) * 193493683070910594786787328 + (213025162610864472832734375 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (5172565768402381344889048505656011 : Int) * 3962750629292248981233404477440000 * 193493683070910594786787328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F02AtanValue.hi)) = N3.frac (5172565768402381344889048505656011) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt79 : (1435189023941 : Int) * 3962750629292248981233404477440000 ≤ (5172565768386065013678835564812049 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5172565768386065013678835564812049 : Int) * 1099511627776 < ((1435189023941 : Int)+1) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F02AtanValue.lo))) = N3.frac (1435189023941) 1099511627776 := root129_rdn_cert (1435189023941 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt83 : ((1435189023946 : Int)-1) * 3962750629292248981233404477440000 < (5172565768402381344889048505656011 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5172565768402381344889048505656011 : Int) * 1099511627776 ≤ (1435189023946 : Int) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F02AtanValue.hi))) = N3.frac (1435189023946) 1099511627776 := root129_rup_cert (1435189023946 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082F02.g.lo = N3.frac (1435189023941) (1099511627776) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1435189023941 : Int) * 1099511627776 = (1435189023941 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F02AtanValue.lo))) = q11EdgeS005G022082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082F02.g.hi = N3.frac (717594511973) (549755813888) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1435189023946 : Int) * 549755813888 = (717594511973 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F02AtanValue.hi))) = q11EdgeS005G022082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082F02.l.lo = N3.frac (2359910762181) (2199023255552) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2359910762181 : Int) * 2199023255552 = (2359910762181 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.lo) = q11EdgeS005G022082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082F02.l.hi = N3.frac (2359910762183) (2199023255552) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2359910762183 : Int) * 2199023255552 = (2359910762183 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F02LogValue.hi) = q11EdgeS005G022082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082F02.a.lo = N3.frac (698092189855) (549755813888) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (698092189855 : Int) * 549755813888 = (698092189855 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082F02AtanValue.lo = q11EdgeS005G022082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082F02.a.hi = N3.frac (21815380933) (17179869184) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (21815380933 : Int) * 17179869184 = (21815380933 : Int) * 17179869184 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082F02AtanValue.hi = q11EdgeS005G022082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082F02_exact : edge (q11EdgeS005G022082X + frequencyEdge 2) q11EdgeS005G022082Y = q11EdgeS005G022082F02 := by
  rw [q11EdgeS005G022082F02U_exact]
  exact q11EdgeS005G022082F02AtU_exact

end Li2Lean.P0.Q11Data
end
