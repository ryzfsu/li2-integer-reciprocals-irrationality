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

def q11EdgeS005G022082P01U : Rat := ((-73749672144848128697 : Rat) / 901025175447159422500)
def q11EdgeS005G022082P01LogArgument : Rat := ((615700810635605201660330117655022674917809 : Rat) / 811846366789584419021874424130533506250000)
def q11EdgeS005G022082P01AtanArgument : Rat := ((-73749672144848128697 : Rat) / 781192547643750000000)
theorem q11EdgeS005G022082P01U_exact : q11EdgeS005G022082X - pinnedEdge 1 = q11EdgeS005G022082P01U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 32 - (12 : Int) * 1802050350894318845000) * (901025175447159422500 : Int) = (-73749672144848128697 : Int) * 1802050350894318845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X - pinnedEdge 1) = N3.frac (-73749672144848128697) (901025175447159422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082P01U = N3.frac (-73749672144848128697) (901025175447159422500) := by simp only [q11EdgeS005G022082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-73749672144848128697 : Int) * 901025175447159422500 = (-73749672144848128697 : Int) * 901025175447159422500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X - pinnedEdge 1) = q11EdgeS005G022082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082P01LogArgument_exact : q11EdgeS005G022082P01U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082P01LogArgument := by
  have hBridge1 : q11EdgeS005G022082P01U = N3.frac (-73749672144848128697) (901025175447159422500) := by simp only [q11EdgeS005G022082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-73749672144848128697 : Int) * (-73749672144848128697 : Int) * (811846366789584419021874424130533506250000 : Int) = (5439014141472587983416055155022674917809 : Int) * 901025175447159422500 * 901025175447159422500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P01U * q11EdgeS005G022082P01U) = N3.frac (5439014141472587983416055155022674917809) (811846366789584419021874424130533506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01U ^ 2) = (q11EdgeS005G022082P01U * q11EdgeS005G022082P01U) := pow_two q11EdgeS005G022082P01U
  have hBridge8 : (q11EdgeS005G022082P01U ^ 2) = N3.frac (5439014141472587983416055155022674917809) (811846366789584419021874424130533506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (312477019057500000 : Int) * (312477019057500000 : Int) * (129895418686333507043499907860885361 : Int) = (97641887439061218188306250000000000 : Int) * 360410070178863769 * 360410070178863769 := by decide +kernel
  have hBridge14 : (q11EdgeS005G022082Y * q11EdgeS005G022082Y) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G022082Y ^ 2) = (q11EdgeS005G022082Y * q11EdgeS005G022082Y) := pow_two q11EdgeS005G022082Y
  have hBridge16 : (q11EdgeS005G022082Y ^ 2) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := hBridge15.trans hBridge14
  have hInt17 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((5439014141472587983416055155022674917809 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 811846366789584419021874424130533506250000) * (811846366789584419021874424130533506250000 : Int) = (615700810635605201660330117655022674917809 : Int) * 811846366789584419021874424130533506250000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082P01U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (615700810635605201660330117655022674917809) (811846366789584419021874424130533506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082P01LogArgument = N3.frac (615700810635605201660330117655022674917809) (811846366789584419021874424130533506250000) := by simp only [q11EdgeS005G022082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (615700810635605201660330117655022674917809 : Int) * 811846366789584419021874424130533506250000 = (615700810635605201660330117655022674917809 : Int) * 811846366789584419021874424130533506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082P01U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082P01AtanArgument_exact : q11EdgeS005G022082P01U / q11EdgeS005G022082Y = q11EdgeS005G022082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G022082P01U = N3.frac (-73749672144848128697) (901025175447159422500) := by simp only [q11EdgeS005G022082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-73749672144848128697 : Int) * 360410070178863769 * (781192547643750000000 : Int) = (-73749672144848128697 : Int) * 901025175447159422500 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P01U / q11EdgeS005G022082Y) = N3.frac (-73749672144848128697) (781192547643750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082P01AtanArgument = N3.frac (-73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-73749672144848128697 : Int) * 781192547643750000000 = (-73749672144848128697 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P01U / q11EdgeS005G022082Y) = q11EdgeS005G022082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082P01LogK : Int := 0
def q11EdgeS005G022082P01LogDown : Rat := ((833864913631 : Rat) / 1099511627776)
def q11EdgeS005G022082P01LogUp : Rat := ((26058278551 : Rat) / 34359738368)
def q11EdgeS005G022082P01LogY : Rat := ((-265646714145 : Rat) / 1933376541407)
theorem q11EdgeS005G022082P01LogK_exact : logRed q11EdgeS005G022082P01LogArgument = q11EdgeS005G022082P01LogK := by
  have hBridge1 : q11EdgeS005G022082P01LogArgument = N3.frac (615700810635605201660330117655022674917809) (811846366789584419021874424130533506250000) := by simp only [q11EdgeS005G022082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (811846366789584419021874424130533506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-253004016943581633927585307333094605214911 : Int) * 615700810635605201660330117655022674917809 + (191877163831172937212402127395985934682273 : Int) * 811846366789584419021874424130533506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082P01LogArgument.num = (615700810635605201660330117655022674917809 : Int) ∧ q11EdgeS005G022082P01LogArgument.den = (811846366789584419021874424130533506250000 : Nat) := N3.canonical hInt2 (-253004016943581633927585307333094605214911) (191877163831172937212402127395985934682273) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 615700810635605201660330117655022674917809 := by decide +kernel
  have hInt6 : (615700810635605201660330117655022674917809 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 615700810635605201660330117655022674917809 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 139 ≤ 811846366789584419021874424130533506250000 := by decide +kernel
  have hInt9 : (811846366789584419021874424130533506250000 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 811846366789584419021874424130533506250000 = 139 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (405923183394792209510937212065266753125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (615700810635605201660330117655022674917809 : Int) * 2 * (405923183394792209510937212065266753125000 : Int) = (615700810635605201660330117655022674917809 : Int) * 811846366789584419021874424130533506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G022082P01LogArgument / pow2z (-1 : Int)) = N3.frac (615700810635605201660330117655022674917809) (405923183394792209510937212065266753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (405923183394792209510937212065266753125000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 405923183394792209510937212065266753125000 < (615700810635605201660330117655022674917809 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G022082P01LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (138 : Int) - 139 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 615700810635605201660330117655022674917809 : Int) - (Nat.log2 811846366789584419021874424130533506250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G022082P01LogArgument (-1) he hBridge43
theorem q11EdgeS005G022082P01LogDown_exact : rdn (q11EdgeS005G022082P01LogArgument / pow2z q11EdgeS005G022082P01LogK) = q11EdgeS005G022082P01LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P01LogArgument = N3.frac (615700810635605201660330117655022674917809) (811846366789584419021874424130533506250000) := by simp only [q11EdgeS005G022082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (615700810635605201660330117655022674917809 : Int) * 1 * (811846366789584419021874424130533506250000 : Int) = (615700810635605201660330117655022674917809 : Int) * 811846366789584419021874424130533506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P01LogArgument / pow2z q11EdgeS005G022082P01LogK) = N3.frac (615700810635605201660330117655022674917809) (811846366789584419021874424130533506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (811846366789584419021874424130533506250000 : Nat) := by decide +kernel
  have hInt17 : (833864913631 : Int) * 811846366789584419021874424130533506250000 ≤ (615700810635605201660330117655022674917809 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (615700810635605201660330117655022674917809 : Int) * 1099511627776 < ((833864913631 : Int)+1) * 811846366789584419021874424130533506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082P01LogArgument / pow2z q11EdgeS005G022082P01LogK)) = N3.frac (833864913631) 1099511627776 := root129_rdn_cert (833864913631 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P01LogDown = N3.frac (833864913631) (1099511627776) := by simp only [q11EdgeS005G022082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (833864913631 : Int) * 1099511627776 = (833864913631 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082P01LogArgument / pow2z q11EdgeS005G022082P01LogK)) = q11EdgeS005G022082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P01LogUp_exact : rup (q11EdgeS005G022082P01LogArgument / pow2z q11EdgeS005G022082P01LogK) = q11EdgeS005G022082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P01LogArgument = N3.frac (615700810635605201660330117655022674917809) (811846366789584419021874424130533506250000) := by simp only [q11EdgeS005G022082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (615700810635605201660330117655022674917809 : Int) * 1 * (811846366789584419021874424130533506250000 : Int) = (615700810635605201660330117655022674917809 : Int) * 811846366789584419021874424130533506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P01LogArgument / pow2z q11EdgeS005G022082P01LogK) = N3.frac (615700810635605201660330117655022674917809) (811846366789584419021874424130533506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (811846366789584419021874424130533506250000 : Nat) := by decide +kernel
  have hInt17 : ((833864913632 : Int)-1) * 811846366789584419021874424130533506250000 < (615700810635605201660330117655022674917809 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (615700810635605201660330117655022674917809 : Int) * 1099511627776 ≤ (833864913632 : Int) * 811846366789584419021874424130533506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082P01LogArgument / pow2z q11EdgeS005G022082P01LogK)) = N3.frac (833864913632) 1099511627776 := root129_rup_cert (833864913632 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P01LogUp = N3.frac (26058278551) (34359738368) := by simp only [q11EdgeS005G022082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (833864913632 : Int) * 34359738368 = (26058278551 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082P01LogArgument / pow2z q11EdgeS005G022082P01LogK)) = q11EdgeS005G022082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P01LogY_exact : logCoordinate q11EdgeS005G022082P01LogDown = q11EdgeS005G022082P01LogY := by
  have hBridge1 : q11EdgeS005G022082P01LogDown = N3.frac (833864913631) (1099511627776) := by simp only [q11EdgeS005G022082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((833864913631 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-265646714145 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082P01LogDown - (1 : Rat)) = N3.frac (-265646714145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((833864913631 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1933376541407 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P01LogDown + (1 : Rat)) = N3.frac (1933376541407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-265646714145 : Int) * 1099511627776 * (1933376541407 : Int) = (-265646714145 : Int) * 1099511627776 * (1933376541407 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082P01LogDown - (1 : Rat)) / (q11EdgeS005G022082P01LogDown + (1 : Rat))) = N3.frac (-265646714145) (1933376541407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082P01LogDown = ((q11EdgeS005G022082P01LogDown - (1 : Rat)) / (q11EdgeS005G022082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082P01LogDown = N3.frac (-265646714145) (1933376541407) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-265646714145 : Int) * 1933376541407 = (-265646714145 : Int) * 1933376541407 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082P01LogDown = q11EdgeS005G022082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082P01LogH0 : Rat := ((56547158943710001489634759319039112783882880805839624449090402371372171263050910552510580391737575032882544378344666349429148 : Rat) / 56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173)
def q11EdgeS005G022082P01LogH1 : Rat := ((15204795778898144213875487189834752464351616984859331587275402355696963026693288755884129893870012397 : Rat) / 45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631)
def q11EdgeS005G022082P01LogH2 : Rat := ((4076550536554222624095597412442042608662539714386814859487118118050801380448 : Rat) / 20107561153806009017660043172191381186469948326047965134233996551114489932865)
def q11EdgeS005G022082P01LogH3 : Rat := ((155986191903171960110800907673497216671131055011511 : Rat) / 1075861841523116091961488937378186859783802030326477)
def q11EdgeS005G022082P01LogH4 : Rat := ((41752506950116143128665364 : Rat) / 370056540235426425368425251)
def q11EdgeS005G022082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P01LogP1 : Rat := ((70568176736035343081025 : Rat) / 3737944850862893185539649)
def q11EdgeS005G022082P01LogP2 : Rat := ((4979867567848319807272335185202176339715050625 : Rat) / 13972231708092416778720635550366063114075351043201)
def q11EdgeS005G022082P01LogP3 : Rat := ((351420174649970707263187840284637010359540827283568146959651351890625 : Rat) / 52227431568327296149766345901795795289532333314410299049958432600297376449)
def q11EdgeS005G022082P01LogP4 : Rat := ((24799080993307540079078031945693084496497714688474338799189176340828056806635621146312890625 : Rat) / 195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401)
def q11EdgeS005G022082P01LogP5 : Rat := ((1750025930426981397430673980150481830552186472241502212640885890707637129581827189633457205895862839873361337890625 : Rat) / 729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249)
def q11EdgeS005G022082P01LogP6 : Rat := ((123496139151015914505126989555231317731264317165396682462756429161134400674549174205521104107082753413477078338716969248004170761962890625 : Rat) / 2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601)
theorem q11EdgeS005G022082P01LogH6_exact : hsum (q11EdgeS005G022082P01LogY ^ 2) 6 0 = q11EdgeS005G022082P01LogH6 := by
  have hBridge1 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge8 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082P01LogH5_exact : hsum (q11EdgeS005G022082P01LogY ^ 2) 5 1 = q11EdgeS005G022082P01LogH5 := by
  have hBridge1 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge8 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70568176736035343081025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3737944850862893185539649 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH6)) = q11EdgeS005G022082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 5 0 q11EdgeS005G022082P01LogH6 q11EdgeS005G022082P01LogH5 q11EdgeS005G022082P01LogH6_exact hBridge32
theorem q11EdgeS005G022082P01LogH4_exact : hsum (q11EdgeS005G022082P01LogY ^ 2) 4 2 = q11EdgeS005G022082P01LogH4 := by
  have hBridge1 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge8 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P01LogH4 = N3.frac (41752506950116143128665364) (370056540235426425368425251) := by simp only [q11EdgeS005G022082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41117393359491825040936139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70568176736035343081025 : Int) * (1 : Int) * (41117393359491825040936139 : Int) = (70568176736035343081025 : Int) * 3737944850862893185539649 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH5) = N3.frac (70568176736035343081025) (41117393359491825040936139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41117393359491825040936139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (370056540235426425368425251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41117393359491825040936139 + (70568176736035343081025 : Int) * 9) * (370056540235426425368425251 : Int) = (41752506950116143128665364 : Int) * 9 * 41117393359491825040936139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH5)) = N3.frac (41752506950116143128665364) (370056540235426425368425251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (370056540235426425368425251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (370056540235426425368425251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41752506950116143128665364 : Int) * 370056540235426425368425251 = (41752506950116143128665364 : Int) * 370056540235426425368425251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH5)) = q11EdgeS005G022082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 4 1 q11EdgeS005G022082P01LogH5 q11EdgeS005G022082P01LogH4 q11EdgeS005G022082P01LogH5_exact hBridge32
theorem q11EdgeS005G022082P01LogH3_exact : hsum (q11EdgeS005G022082P01LogY ^ 2) 3 3 = q11EdgeS005G022082P01LogH3 := by
  have hBridge1 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge8 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P01LogH3 = N3.frac (155986191903171960110800907673497216671131055011511) (1075861841523116091961488937378186859783802030326477) := by simp only [q11EdgeS005G022082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P01LogH4 = N3.frac (41752506950116143128665364) (370056540235426425368425251) := by simp only [q11EdgeS005G022082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (370056540235426425368425251 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (153694548789016584565926991054026694254828861475211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70568176736035343081025 : Int) * (41752506950116143128665364 : Int) * (153694548789016584565926991054026694254828861475211 : Int) = (327377587736482220696273802781503202328884790900 : Int) * 3737944850862893185539649 * 370056540235426425368425251 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH4) = N3.frac (327377587736482220696273802781503202328884790900) (153694548789016584565926991054026694254828861475211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (153694548789016584565926991054026694254828861475211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1075861841523116091961488937378186859783802030326477 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 153694548789016584565926991054026694254828861475211 + (327377587736482220696273802781503202328884790900 : Int) * 7) * (1075861841523116091961488937378186859783802030326477 : Int) = (155986191903171960110800907673497216671131055011511 : Int) * 7 * 153694548789016584565926991054026694254828861475211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH4)) = N3.frac (155986191903171960110800907673497216671131055011511) (1075861841523116091961488937378186859783802030326477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1075861841523116091961488937378186859783802030326477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1075861841523116091961488937378186859783802030326477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (155986191903171960110800907673497216671131055011511 : Int) * 1075861841523116091961488937378186859783802030326477 = (155986191903171960110800907673497216671131055011511 : Int) * 1075861841523116091961488937378186859783802030326477 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH4)) = q11EdgeS005G022082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 3 2 q11EdgeS005G022082P01LogH4 q11EdgeS005G022082P01LogH3 q11EdgeS005G022082P01LogH4_exact hBridge32
theorem q11EdgeS005G022082P01LogH2_exact : hsum (q11EdgeS005G022082P01LogY ^ 2) 2 4 = q11EdgeS005G022082P01LogH2 := by
  have hBridge1 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge8 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P01LogH2 = N3.frac (4076550536554222624095597412442042608662539714386814859487118118050801380448) (20107561153806009017660043172191381186469948326047965134233996551114489932865) := by simp only [q11EdgeS005G022082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P01LogH3 = N3.frac (155986191903171960110800907673497216671131055011511) (1075861841523116091961488937378186859783802030326477) := by simp only [q11EdgeS005G022082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1075861841523116091961488937378186859783802030326477 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4021512230761201803532008634438276237293989665209593026846799310222897986573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70568176736035343081025 : Int) * (155986191903171960110800907673497216671131055011511 : Int) * (4021512230761201803532008634438276237293989665209593026846799310222897986573 : Int) = (11007661158604164112717755600753274273710009835444366528063761565580678775 : Int) * 3737944850862893185539649 * 1075861841523116091961488937378186859783802030326477 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH3) = N3.frac (11007661158604164112717755600753274273710009835444366528063761565580678775) (4021512230761201803532008634438276237293989665209593026846799310222897986573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4021512230761201803532008634438276237293989665209593026846799310222897986573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20107561153806009017660043172191381186469948326047965134233996551114489932865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4021512230761201803532008634438276237293989665209593026846799310222897986573 + (11007661158604164112717755600753274273710009835444366528063761565580678775 : Int) * 5) * (20107561153806009017660043172191381186469948326047965134233996551114489932865 : Int) = (4076550536554222624095597412442042608662539714386814859487118118050801380448 : Int) * 5 * 4021512230761201803532008634438276237293989665209593026846799310222897986573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH3)) = N3.frac (4076550536554222624095597412442042608662539714386814859487118118050801380448) (20107561153806009017660043172191381186469948326047965134233996551114489932865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20107561153806009017660043172191381186469948326047965134233996551114489932865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20107561153806009017660043172191381186469948326047965134233996551114489932865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4076550536554222624095597412442042608662539714386814859487118118050801380448 : Int) * 20107561153806009017660043172191381186469948326047965134233996551114489932865 = (4076550536554222624095597412442042608662539714386814859487118118050801380448 : Int) * 20107561153806009017660043172191381186469948326047965134233996551114489932865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH3)) = q11EdgeS005G022082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 2 3 q11EdgeS005G022082P01LogH3 q11EdgeS005G022082P01LogH2 q11EdgeS005G022082P01LogH3_exact hBridge32
theorem q11EdgeS005G022082P01LogH1_exact : hsum (q11EdgeS005G022082P01LogY ^ 2) 1 5 = q11EdgeS005G022082P01LogH1 := by
  have hBridge1 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge8 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P01LogH1 = N3.frac (15204795778898144213875487189834752464351616984859331587275402355696963026693288755884129893870012397) (45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631) := by simp only [q11EdgeS005G022082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P01LogH2 = N3.frac (4076550536554222624095597412442042608662539714386814859487118118050801380448) (20107561153806009017660043172191381186469948326047965134233996551114489932865) := by simp only [q11EdgeS005G022082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20107561153806009017660043172191381186469948326047965134233996551114489932865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15032190935655981360811376937749618276162636400897830282047158868961550712184802403576539880561132877 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70568176736035343081025 : Int) * (4076550536554222624095597412442042608662539714386814859487118118050801380448 : Int) * (15032190935655981360811376937749618276162636400897830282047158868961550712184802403576539880561132877 : Int) = (57534947747387617688036750695044729396326861320500435076081162245137438169495450769196671102959840 : Int) * 3737944850862893185539649 * 20107561153806009017660043172191381186469948326047965134233996551114489932865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH2) = N3.frac (57534947747387617688036750695044729396326861320500435076081162245137438169495450769196671102959840) (15032190935655981360811376937749618276162636400897830282047158868961550712184802403576539880561132877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15032190935655981360811376937749618276162636400897830282047158868961550712184802403576539880561132877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15032190935655981360811376937749618276162636400897830282047158868961550712184802403576539880561132877 + (57534947747387617688036750695044729396326861320500435076081162245137438169495450769196671102959840 : Int) * 3) * (45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631 : Int) = (15204795778898144213875487189834752464351616984859331587275402355696963026693288755884129893870012397 : Int) * 3 * 15032190935655981360811376937749618276162636400897830282047158868961550712184802403576539880561132877 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH2)) = N3.frac (15204795778898144213875487189834752464351616984859331587275402355696963026693288755884129893870012397) (45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15204795778898144213875487189834752464351616984859331587275402355696963026693288755884129893870012397 : Int) * 45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631 = (15204795778898144213875487189834752464351616984859331587275402355696963026693288755884129893870012397 : Int) * 45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH2)) = q11EdgeS005G022082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 1 4 q11EdgeS005G022082P01LogH2 q11EdgeS005G022082P01LogH1 q11EdgeS005G022082P01LogH2_exact hBridge32
theorem q11EdgeS005G022082P01LogH0_exact : hsum (q11EdgeS005G022082P01LogY ^ 2) 0 6 = q11EdgeS005G022082P01LogH0 := by
  have hBridge1 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge8 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P01LogH0 = N3.frac (56547158943710001489634759319039112783882880805839624449090402371372171263050910552510580391737575032882544378344666349429148) (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173) := by simp only [q11EdgeS005G022082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P01LogH1 = N3.frac (15204795778898144213875487189834752464351616984859331587275402355696963026693288755884129893870012397) (45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631) := by simp only [q11EdgeS005G022082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70568176736035343081025 : Int) * (15204795778898144213875487189834752464351616984859331587275402355696963026693288755884129893870012397 : Int) * (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 : Int) = (357658238586869468185454446202178643604062708749213715057621217232283479910198786741637229476840964030119222896988308488975 : Int) * 3737944850862893185539649 * 45096572806967944082434130813248854828487909202693490846141476606884652136554407210729619641683398631 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH1) = N3.frac (357658238586869468185454446202178643604062708749213715057621217232283479910198786741637229476840964030119222896988308488975) (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 + (357658238586869468185454446202178643604062708749213715057621217232283479910198786741637229476840964030119222896988308488975 : Int) * 1) * (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 : Int) = (56547158943710001489634759319039112783882880805839624449090402371372171263050910552510580391737575032882544378344666349429148 : Int) * 1 * 56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH1)) = N3.frac (56547158943710001489634759319039112783882880805839624449090402371372171263050910552510580391737575032882544378344666349429148) (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56547158943710001489634759319039112783882880805839624449090402371372171263050910552510580391737575032882544378344666349429148 : Int) * 56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 = (56547158943710001489634759319039112783882880805839624449090402371372171263050910552510580391737575032882544378344666349429148 : Int) * 56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P01LogY ^ 2) * q11EdgeS005G022082P01LogH1)) = q11EdgeS005G022082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 0 5 q11EdgeS005G022082P01LogH1 q11EdgeS005G022082P01LogH0 q11EdgeS005G022082P01LogH1_exact hBridge32
theorem q11EdgeS005G022082P01LogP0_exact : (q11EdgeS005G022082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P01LogP0 := by
  have hBridge1 : q11EdgeS005G022082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082P01LogP1_exact : (q11EdgeS005G022082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P01LogP1 := by
  have hBridge1 : q11EdgeS005G022082P01LogP1 = N3.frac (70568176736035343081025) (3737944850862893185539649) := by simp only [q11EdgeS005G022082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge10 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (70568176736035343081025 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1 * 3737944850862893185539649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P01LogP0 * (q11EdgeS005G022082P01LogY ^ 2)) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70568176736035343081025 : Int) * 3737944850862893185539649 = (70568176736035343081025 : Int) * 3737944850862893185539649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P01LogP0 * (q11EdgeS005G022082P01LogY ^ 2)) = q11EdgeS005G022082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 0 q11EdgeS005G022082P01LogP0 q11EdgeS005G022082P01LogP1 q11EdgeS005G022082P01LogP0_exact hBridge19
theorem q11EdgeS005G022082P01LogP2_exact : (q11EdgeS005G022082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P01LogP2 := by
  have hBridge1 : q11EdgeS005G022082P01LogP2 = N3.frac (4979867567848319807272335185202176339715050625) (13972231708092416778720635550366063114075351043201) := by simp only [q11EdgeS005G022082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P01LogP1 = N3.frac (70568176736035343081025) (3737944850862893185539649) := by simp only [q11EdgeS005G022082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge10 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge9.trans hBridge8
  have hInt11 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13972231708092416778720635550366063114075351043201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (70568176736035343081025 : Int) * (70568176736035343081025 : Int) * (13972231708092416778720635550366063114075351043201 : Int) = (4979867567848319807272335185202176339715050625 : Int) * 3737944850862893185539649 * 3737944850862893185539649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P01LogP1 * (q11EdgeS005G022082P01LogY ^ 2)) = N3.frac (4979867567848319807272335185202176339715050625) (13972231708092416778720635550366063114075351043201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13972231708092416778720635550366063114075351043201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13972231708092416778720635550366063114075351043201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4979867567848319807272335185202176339715050625 : Int) * 13972231708092416778720635550366063114075351043201 = (4979867567848319807272335185202176339715050625 : Int) * 13972231708092416778720635550366063114075351043201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P01LogP1 * (q11EdgeS005G022082P01LogY ^ 2)) = q11EdgeS005G022082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 1 q11EdgeS005G022082P01LogP1 q11EdgeS005G022082P01LogP2 q11EdgeS005G022082P01LogP1_exact hBridge19
theorem q11EdgeS005G022082P01LogP3_exact : (q11EdgeS005G022082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P01LogP3 := by
  have hBridge1 : q11EdgeS005G022082P01LogP3 = N3.frac (351420174649970707263187840284637010359540827283568146959651351890625) (52227431568327296149766345901795795289532333314410299049958432600297376449) := by simp only [q11EdgeS005G022082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P01LogP2 = N3.frac (4979867567848319807272335185202176339715050625) (13972231708092416778720635550366063114075351043201) := by simp only [q11EdgeS005G022082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge10 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge9.trans hBridge8
  have hInt11 : (13972231708092416778720635550366063114075351043201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52227431568327296149766345901795795289532333314410299049958432600297376449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4979867567848319807272335185202176339715050625 : Int) * (70568176736035343081025 : Int) * (52227431568327296149766345901795795289532333314410299049958432600297376449 : Int) = (351420174649970707263187840284637010359540827283568146959651351890625 : Int) * 13972231708092416778720635550366063114075351043201 * 3737944850862893185539649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P01LogP2 * (q11EdgeS005G022082P01LogY ^ 2)) = N3.frac (351420174649970707263187840284637010359540827283568146959651351890625) (52227431568327296149766345901795795289532333314410299049958432600297376449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52227431568327296149766345901795795289532333314410299049958432600297376449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (52227431568327296149766345901795795289532333314410299049958432600297376449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (351420174649970707263187840284637010359540827283568146959651351890625 : Int) * 52227431568327296149766345901795795289532333314410299049958432600297376449 = (351420174649970707263187840284637010359540827283568146959651351890625 : Int) * 52227431568327296149766345901795795289532333314410299049958432600297376449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P01LogP2 * (q11EdgeS005G022082P01LogY ^ 2)) = q11EdgeS005G022082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 2 q11EdgeS005G022082P01LogP2 q11EdgeS005G022082P01LogP3 q11EdgeS005G022082P01LogP2_exact hBridge19
theorem q11EdgeS005G022082P01LogP4_exact : (q11EdgeS005G022082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P01LogP4 := by
  have hBridge1 : q11EdgeS005G022082P01LogP4 = N3.frac (24799080993307540079078031945693084496497714688474338799189176340828056806635621146312890625) (195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401) := by simp only [q11EdgeS005G022082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P01LogP3 = N3.frac (351420174649970707263187840284637010359540827283568146959651351890625) (52227431568327296149766345901795795289532333314410299049958432600297376449) := by simp only [q11EdgeS005G022082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge10 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge9.trans hBridge8
  have hInt11 : (52227431568327296149766345901795795289532333314410299049958432600297376449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (351420174649970707263187840284637010359540827283568146959651351890625 : Int) * (70568176736035343081025 : Int) * (195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401 : Int) = (24799080993307540079078031945693084496497714688474338799189176340828056806635621146312890625 : Int) * 52227431568327296149766345901795795289532333314410299049958432600297376449 * 3737944850862893185539649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P01LogP3 * (q11EdgeS005G022082P01LogY ^ 2)) = N3.frac (24799080993307540079078031945693084496497714688474338799189176340828056806635621146312890625) (195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24799080993307540079078031945693084496497714688474338799189176340828056806635621146312890625 : Int) * 195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401 = (24799080993307540079078031945693084496497714688474338799189176340828056806635621146312890625 : Int) * 195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P01LogP3 * (q11EdgeS005G022082P01LogY ^ 2)) = q11EdgeS005G022082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 3 q11EdgeS005G022082P01LogP3 q11EdgeS005G022082P01LogP4 q11EdgeS005G022082P01LogP3_exact hBridge19
theorem q11EdgeS005G022082P01LogP5_exact : (q11EdgeS005G022082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P01LogP5 := by
  have hBridge1 : q11EdgeS005G022082P01LogP5 = N3.frac (1750025930426981397430673980150481830552186472241502212640885890707637129581827189633457205895862839873361337890625) (729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249) := by simp only [q11EdgeS005G022082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P01LogP4 = N3.frac (24799080993307540079078031945693084496497714688474338799189176340828056806635621146312890625) (195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401) := by simp only [q11EdgeS005G022082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge10 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge9.trans hBridge8
  have hInt11 : (195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24799080993307540079078031945693084496497714688474338799189176340828056806635621146312890625 : Int) * (70568176736035343081025 : Int) * (729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249 : Int) = (1750025930426981397430673980150481830552186472241502212640885890707637129581827189633457205895862839873361337890625 : Int) * 195223258904623134555991908282462575015099174037634159507105959337162996262140290955539478968326401 * 3737944850862893185539649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P01LogP4 * (q11EdgeS005G022082P01LogY ^ 2)) = N3.frac (1750025930426981397430673980150481830552186472241502212640885890707637129581827189633457205895862839873361337890625) (729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1750025930426981397430673980150481830552186472241502212640885890707637129581827189633457205895862839873361337890625 : Int) * 729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249 = (1750025930426981397430673980150481830552186472241502212640885890707637129581827189633457205895862839873361337890625 : Int) * 729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P01LogP4 * (q11EdgeS005G022082P01LogY ^ 2)) = q11EdgeS005G022082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 4 q11EdgeS005G022082P01LogP4 q11EdgeS005G022082P01LogP5 q11EdgeS005G022082P01LogP4_exact hBridge19
theorem q11EdgeS005G022082P01LogP6_exact : (q11EdgeS005G022082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P01LogP6 := by
  have hBridge1 : q11EdgeS005G022082P01LogP6 = N3.frac (123496139151015914505126989555231317731264317165396682462756429161134400674549174205521104107082753413477078338716969248004170761962890625) (2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601) := by simp only [q11EdgeS005G022082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P01LogP5 = N3.frac (1750025930426981397430673980150481830552186472241502212640885890707637129581827189633457205895862839873361337890625) (729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249) := by simp only [q11EdgeS005G022082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge10 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge9.trans hBridge8
  have hInt11 : (729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1750025930426981397430673980150481830552186472241502212640885890707637129581827189633457205895862839873361337890625 : Int) * (70568176736035343081025 : Int) * (2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601 : Int) = (123496139151015914505126989555231317731264317165396682462756429161134400674549174205521104107082753413477078338716969248004170761962890625 : Int) * 729733775391209506772068894452427716107517118144031308234191963040777763417411841113882378730658884011070456564255558973249 * 3737944850862893185539649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P01LogP5 * (q11EdgeS005G022082P01LogY ^ 2)) = N3.frac (123496139151015914505126989555231317731264317165396682462756429161134400674549174205521104107082753413477078338716969248004170761962890625) (2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (123496139151015914505126989555231317731264317165396682462756429161134400674549174205521104107082753413477078338716969248004170761962890625 : Int) * 2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601 = (123496139151015914505126989555231317731264317165396682462756429161134400674549174205521104107082753413477078338716969248004170761962890625 : Int) * 2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P01LogP5 * (q11EdgeS005G022082P01LogY ^ 2)) = q11EdgeS005G022082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01LogY ^ 2) 5 q11EdgeS005G022082P01LogP5 q11EdgeS005G022082P01LogP6 q11EdgeS005G022082P01LogP5_exact hBridge19
def q11EdgeS005G022082P01LogPositive : QI := ⟨((-38008738499 : Rat) / 137438953472), ((-152034953981 : Rat) / 549755813888)⟩
theorem q11EdgeS005G022082P01LogPositive_exact : logPos q11EdgeS005G022082P01LogArgument q11EdgeS005G022082P01LogK = q11EdgeS005G022082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082P01LogArgument q11EdgeS005G022082P01LogK q11EdgeS005G022082P01LogDown q11EdgeS005G022082P01LogUp q11EdgeS005G022082P01LogY q11EdgeS005G022082P01LogH0 q11EdgeS005G022082P01LogP6 q11EdgeS005G022082P01LogPositive
    q11EdgeS005G022082P01LogDown_exact q11EdgeS005G022082P01LogUp_exact q11EdgeS005G022082P01LogY_exact q11EdgeS005G022082P01LogH0_exact q11EdgeS005G022082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P01LogDown = N3.frac (833864913631) (1099511627776) := by simp only [q11EdgeS005G022082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P01LogUp = N3.frac (26058278551) (34359738368) := by simp only [q11EdgeS005G022082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P01LogY = N3.frac (-265646714145) (1933376541407) := by simp only [q11EdgeS005G022082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082P01LogH0 = N3.frac (56547158943710001489634759319039112783882880805839624449090402371372171263050910552510580391737575032882544378344666349429148) (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173) := by simp only [q11EdgeS005G022082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P01LogP6 = N3.frac (123496139151015914505126989555231317731264317165396682462756429161134400674549174205521104107082753413477078338716969248004170761962890625) (2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601) := by simp only [q11EdgeS005G022082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (833864913631 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1933376541407 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-265646714145 : Int) * 1 < (0 : Int) * 1933376541407 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082P01LogY) = N3.frac (265646714145) (1933376541407) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-265646714145) (1933376541407))
  have hInt18 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-265646714145 : Int) * (56547158943710001489634759319039112783882880805839624449090402371372171263050910552510580391737575032882544378344666349429148 : Int) * (108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411 : Int) = (-15021566967631610911494529089280658049774550800587985962741671224010933310923668836124742161411953714615638241834402310012205562686898460 : Int) * 1933376541407 * 56189500705123132021449304872836934140278818097090410734032781154139887783140711765768943162260734068852425155447678040940173 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0) = N3.frac (-15021566967631610911494529089280658049774550800587985962741671224010933310923668836124742161411953714615638241834402310012205562686898460) (108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15021566967631610911494529089280658049774550800587985962741671224010933310923668836124742161411953714615638241834402310012205562686898460 : Int) * (108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411 : Int) = (-30043133935263221822989058178561316099549101601175971925483342448021866621847337672249484322823907429231276483668804620024411125373796920 : Int) * 1 * 108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0)) = N3.frac (-30043133935263221822989058178561316099549101601175971925483342448021866621847337672249484322823907429231276483668804620024411125373796920) (108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5273680101428653580914419040416576781609366399606116016710335924111401111039389309653048109881140238316139238134182820040897591784683053580211240775156488928607 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (265646714145 : Int) * (123496139151015914505126989555231317731264317165396682462756429161134400674549174205521104107082753413477078338716969248004170761962890625 : Int) * (5273680101428653580914419040416576781609366399606116016710335924111401111039389309653048109881140238316139238134182820040897591784683053580211240775156488928607 : Int) = (32806343575061067626889228531302934550708841991474749191715191746128812279917859656919872223498997665889468419954918215885319562170922844957275390625 : Int) * 1933376541407 * 2727704608224310613152890542320566167914880047809972799939790411750892561107565459636074568367930708739468169473987258369752184568476107552419849601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) = N3.frac (32806343575061067626889228531302934550708841991474749191715191746128812279917859656919872223498997665889468419954918215885319562170922844957275390625) (5273680101428653580914419040416576781609366399606116016710335924111401111039389309653048109881140238316139238134182820040897591784683053580211240775156488928607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1933376541407 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-265646714145 : Int) * (-265646714145 : Int) * (3737944850862893185539649 : Int) = (70568176736035343081025 : Int) * 1933376541407 * 1933376541407 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) = N3.frac (70568176736035343081025) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082P01LogY ^ 2) = (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogY) := pow_two q11EdgeS005G022082P01LogY
  have hBridge39 : (q11EdgeS005G022082P01LogY ^ 2) = N3.frac (70568176736035343081025) (3737944850862893185539649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3737944850862893185539649 - (70568176736035343081025 : Int) * 1) * (3737944850862893185539649 : Int) = (3667376674126857842458624 : Int) * 1 * 3737944850862893185539649 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2)) = N3.frac (3667376674126857842458624) (3737944850862893185539649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5273680101428653580914419040416576781609366399606116016710335924111401111039389309653048109881140238316139238134182820040897591784683053580211240775156488928607 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3737944850862893185539649 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5174118977791150099565800294161587334512124003298839665852163734838711247284781140637271604686530855256905521935890965826414749202619171652763729249579965612032 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3667376674126857842458624 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (32806343575061067626889228531302934550708841991474749191715191746128812279917859656919872223498997665889468419954918215885319562170922844957275390625 : Int) * 3737944850862893185539649 * (5174118977791150099565800294161587334512124003298839665852163734838711247284781140637271604686530855256905521935890965826414749202619171652763729249579965612032 : Int) = (32806343575061067626889228531302934550708841991474749191715191746128812279917859656919872223498997665889468419954918215885319562170922844957275390625 : Int) * 5273680101428653580914419040416576781609366399606116016710335924111401111039389309653048109881140238316139238134182820040897591784683053580211240775156488928607 * (3667376674126857842458624 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2))) = N3.frac (32806343575061067626889228531302934550708841991474749191715191746128812279917859656919872223498997665889468419954918215885319562170922844957275390625) (5174118977791150099565800294161587334512124003298839665852163734838711247284781140637271604686530855256905521935890965826414749202619171652763729249579965612032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5174118977791150099565800294161587334512124003298839665852163734838711247284781140637271604686530855256905521935890965826414749202619171652763729249579965612032 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2587059488895575049782900147080793667256062001649419832926081867419355623642390570318635802343265427628452760967945482913207374601309585826381864624789982806016 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (32806343575061067626889228531302934550708841991474749191715191746128812279917859656919872223498997665889468419954918215885319562170922844957275390625 : Int) * (2587059488895575049782900147080793667256062001649419832926081867419355623642390570318635802343265427628452760967945482913207374601309585826381864624789982806016 : Int) = (32806343575061067626889228531302934550708841991474749191715191746128812279917859656919872223498997665889468419954918215885319562170922844957275390625 : Int) * 1 * 5174118977791150099565800294161587334512124003298839665852163734838711247284781140637271604686530855256905521935890965826414749202619171652763729249579965612032 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2)))) = N3.frac (32806343575061067626889228531302934550708841991474749191715191746128812279917859656919872223498997665889468419954918215885319562170922844957275390625) (2587059488895575049782900147080793667256062001649419832926081867419355623642390570318635802343265427628452760967945482913207374601309585826381864624789982806016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G022082P01LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G022082P01LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G022082P01LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((26058278551 : Int) * 1099511627776 - (833864913631 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082P01LogUp - q11EdgeS005G022082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (833864913631 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (833864913631 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (833864913631 : Int) = (1 : Int) * 1099511627776 * (833864913631 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P01LogUp - q11EdgeS005G022082P01LogDown) / q11EdgeS005G022082P01LogDown) = N3.frac (1) (833864913631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2587059488895575049782900147080793667256062001649419832926081867419355623642390570318635802343265427628452760967945482913207374601309585826381864624789982806016 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-30043133935263221822989058178561316099549101601175971925483342448021866621847337672249484322823907429231276483668804620024411125373796920 : Int) * 2587059488895575049782900147080793667256062001649419832926081867419355623642390570318635802343265427628452760967945482913207374601309585826381864624789982806016 - (32806343575061067626889228531302934550708841991474749191715191746128812279917859656919872223498997665889468419954918215885319562170922844957275390625 : Int) * 108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411) * (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) = (-55089744308452774913000097808091748245769481046885566656243561639205360599030932837328765084671865248660477254274766658030676909945170100267576523352149644397165 : Int) * 108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411 * 2587059488895575049782900147080793667256062001649419832926081867419355623642390570318635802343265427628452760967945482913207374601309585826381864624789982806016 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2))))) = N3.frac (-55089744308452774913000097808091748245769481046885566656243561639205360599030932837328765084671865248660477254274766658030676909945170100267576523352149644397165) (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082P01LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-55089744308452774913000097808091748245769481046885566656243561639205360599030932837328765084671865248660477254274766658030676909945170100267576523352149644397165 : Int) * 1 + (0 : Int) * 199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232) * (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) = (-55089744308452774913000097808091748245769481046885566656243561639205360599030932837328765084671865248660477254274766658030676909945170100267576523352149644397165 : Int) * 199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2))))) + ((q11EdgeS005G022082P01LogK : Rat) * L2.lo)) = N3.frac (-55089744308452774913000097808091748245769481046885566656243561639205360599030932837328765084671865248660477254274766658030676909945170100267576523352149644397165) (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2587059488895575049782900147080793667256062001649419832926081867419355623642390570318635802343265427628452760967945482913207374601309585826381864624789982806016 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-30043133935263221822989058178561316099549101601175971925483342448021866621847337672249484322823907429231276483668804620024411125373796920 : Int) * 2587059488895575049782900147080793667256062001649419832926081867419355623642390570318635802343265427628452760967945482913207374601309585826381864624789982806016 + (32806343575061067626889228531302934550708841991474749191715191746128812279917859656919872223498997665889468419954918215885319562170922844957275390625 : Int) * 108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411) * (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) = (-55089744303400598002440693393550807051948829126076404989556450263681221070127095746221414697506204926241631613727788521357619504698830887693254405228729234240915 : Int) * 108635462536657148753701109594629783668421702303214339434749366577152306002031681757718631224945219641198876352523756115541773025344243411 * 2587059488895575049782900147080793667256062001649419832926081867419355623642390570318635802343265427628452760967945482913207374601309585826381864624789982806016 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2))))) = N3.frac (-55089744303400598002440693393550807051948829126076404989556450263681221070127095746221414697506204926241631613727788521357619504698830887693254405228729234240915) (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (833864913631 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-55089744303400598002440693393550807051948829126076404989556450263681221070127095746221414697506204926241631613727788521357619504698830887693254405228729234240915 : Int) * 833864913631 + (1 : Int) * 199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232) * (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) = (-55089744303161706093944936258159189298518891596177690816460026090343369342559436423295482879161100892100947255199539674936608407314212948510811650877569689073043 : Int) * 199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 * 833864913631 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2))))) + ((q11EdgeS005G022082P01LogUp - q11EdgeS005G022082P01LogDown) / q11EdgeS005G022082P01LogDown)) = N3.frac (-55089744303161706093944936258159189298518891596177690816460026090343369342559436423295482879161100892100947255199539674936608407314212948510811650877569689073043) (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082P01LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-55089744303161706093944936258159189298518891596177690816460026090343369342559436423295482879161100892100947255199539674936608407314212948510811650877569689073043 : Int) * 1 + (0 : Int) * 199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232) * (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Int) = (-55089744303161706093944936258159189298518891596177690816460026090343369342559436423295482879161100892100947255199539674936608407314212948510811650877569689073043 : Int) * 199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2))))) + ((q11EdgeS005G022082P01LogUp - q11EdgeS005G022082P01LogDown) / q11EdgeS005G022082P01LogDown)) + ((q11EdgeS005G022082P01LogK : Rat) * L2.hi)) = N3.frac (-55089744303161706093944936258159189298518891596177690816460026090343369342559436423295482879161100892100947255199539674936608407314212948510811650877569689073043) (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Nat) := by decide +kernel
  have hInt114 : (-304069907992 : Int) * 199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 ≤ (-55089744308452774913000097808091748245769481046885566656243561639205360599030932837328765084671865248660477254274766658030676909945170100267576523352149644397165 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-55089744308452774913000097808091748245769481046885566656243561639205360599030932837328765084671865248660477254274766658030676909945170100267576523352149644397165 : Int) * 1099511627776 < ((-304069907992 : Int)+1) * 199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2))))) + ((q11EdgeS005G022082P01LogK : Rat) * L2.lo))) = N3.frac (-304069907992) 1099511627776 := root129_rdn_cert (-304069907992 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 : Nat) := by decide +kernel
  have hInt118 : ((-304069907962 : Int)-1) * 199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 < (-55089744303161706093944936258159189298518891596177690816460026090343369342559436423295482879161100892100947255199539674936608407314212948510811650877569689073043 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-55089744303161706093944936258159189298518891596177690816460026090343369342559436423295482879161100892100947255199539674936608407314212948510811650877569689073043 : Int) * 1099511627776 ≤ (-304069907962 : Int) * 199203580644959278833283311325221112378716774127005327135308303791290383020464073914534956780431437927390862594531802184316967844300838108631403576108828676063232 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2))))) + ((q11EdgeS005G022082P01LogUp - q11EdgeS005G022082P01LogDown) / q11EdgeS005G022082P01LogDown)) + ((q11EdgeS005G022082P01LogK : Rat) * L2.hi))) = N3.frac (-304069907962) 1099511627776 := root129_rup_cert (-304069907962 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082P01LogPositive.lo = N3.frac (-38008738499) (137438953472) := by simp only [q11EdgeS005G022082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082P01LogPositive.hi = N3.frac (-152034953981) (549755813888) := by simp only [q11EdgeS005G022082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-304069907992 : Int) * 137438953472 = (-38008738499 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2))))) + ((q11EdgeS005G022082P01LogK : Rat) * L2.lo))) = q11EdgeS005G022082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-304069907962 : Int) * 549755813888 = (-152034953981 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082P01LogY * q11EdgeS005G022082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P01LogY) * q11EdgeS005G022082P01LogP6) / ((1 : Rat) - (q11EdgeS005G022082P01LogY ^ 2))))) + ((q11EdgeS005G022082P01LogUp - q11EdgeS005G022082P01LogDown) / q11EdgeS005G022082P01LogDown)) + ((q11EdgeS005G022082P01LogK : Rat) * L2.hi))) = q11EdgeS005G022082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082P01LogValue : QI := ⟨((-38008738499 : Rat) / 137438953472), ((-152034953981 : Rat) / 549755813888)⟩
theorem q11EdgeS005G022082P01LogValue_exact : logI q11EdgeS005G022082P01LogArgument = q11EdgeS005G022082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082P01LogArgument q11EdgeS005G022082P01LogK q11EdgeS005G022082P01LogPositive q11EdgeS005G022082P01LogValue q11EdgeS005G022082P01LogK_exact q11EdgeS005G022082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P01LogArgument = N3.frac (615700810635605201660330117655022674917809) (811846366789584419021874424130533506250000) := by simp only [q11EdgeS005G022082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (811846366789584419021874424130533506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 811846366789584419021874424130533506250000 < (615700810635605201660330117655022674917809 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P01LogPositive.lo = N3.frac (-38008738499) (137438953472) := by simp only [q11EdgeS005G022082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082P01LogPositive.hi = N3.frac (-152034953981) (549755813888) := by simp only [q11EdgeS005G022082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082P01LogValue.lo = N3.frac (-38008738499) (137438953472) := by simp only [q11EdgeS005G022082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082P01LogValue.hi = N3.frac (-152034953981) (549755813888) := by simp only [q11EdgeS005G022082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-38008738499 : Int) * 137438953472 = (-38008738499 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P01LogPositive.lo = q11EdgeS005G022082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-152034953981 : Int) * 549755813888 = (-152034953981 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082P01LogPositive.hi = q11EdgeS005G022082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082P01AtanMagnitude : Rat := ((73749672144848128697 : Rat) / 781192547643750000000)
def q11EdgeS005G022082P01AtanReduced : Rat := ((73749672144848128697 : Rat) / 781192547643750000000)
def q11EdgeS005G022082P01AtanRatio : Rat := ((73749672144848128697 : Rat) / 781192547643750000000)
def q11EdgeS005G022082P01AtanDown : Rat := ((103801069675 : Rat) / 1099511627776)
def q11EdgeS005G022082P01AtanUp : Rat := ((25950267419 : Rat) / 274877906944)
def q11EdgeS005G022082P01AtanIndex : Nat := 0
theorem q11EdgeS005G022082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082P01AtanArgument = q11EdgeS005G022082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082P01AtanArgument = N3.frac (-73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-73749672144848128697 : Int) * 1 < (0 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G022082P01AtanArgument) = N3.frac (73749672144848128697) (781192547643750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-73749672144848128697) (781192547643750000000))
  have hBridge8 : q11EdgeS005G022082P01AtanMagnitude = N3.frac (73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (73749672144848128697 : Int) * 781192547643750000000 = (73749672144848128697 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G022082P01AtanArgument) = q11EdgeS005G022082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G022082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082P01AtanMagnitude = q11EdgeS005G022082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G022082P01AtanMagnitude = N3.frac (73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (73749672144848128697 : Int) * 1 ≤ (1 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082P01AtanReduced = N3.frac (73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (73749672144848128697 : Int) * 781192547643750000000 = (73749672144848128697 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P01AtanMagnitude = q11EdgeS005G022082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082P01AtanIndex_exact : atIdx q11EdgeS005G022082P01AtanReduced = q11EdgeS005G022082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G022082P01AtanReduced = N3.frac (73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (73749672144848128697 : Int) * 8 < (1 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G022082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G022082P01AtanIndex]
theorem q11EdgeS005G022082P01AtanRatio_exact : (q11EdgeS005G022082P01AtanReduced - (q11EdgeS005G022082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082P01AtanReduced * ((q11EdgeS005G022082P01AtanIndex : Rat) / 4)) = q11EdgeS005G022082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G022082P01AtanReduced = N3.frac (73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G022082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G022082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G022082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((73749672144848128697 : Int) * 1 - (0 : Int) * 781192547643750000000) * (781192547643750000000 : Int) = (73749672144848128697 : Int) * 781192547643750000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082P01AtanReduced - ((q11EdgeS005G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (73749672144848128697) (781192547643750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (73749672144848128697 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 781192547643750000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P01AtanReduced * ((q11EdgeS005G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082P01AtanReduced * ((q11EdgeS005G022082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (73749672144848128697 : Int) * 1 * (781192547643750000000 : Int) = (73749672144848128697 : Int) * 781192547643750000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082P01AtanReduced - ((q11EdgeS005G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P01AtanReduced * ((q11EdgeS005G022082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73749672144848128697) (781192547643750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082P01AtanRatio = N3.frac (73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (73749672144848128697 : Int) * 781192547643750000000 = (73749672144848128697 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082P01AtanReduced - ((q11EdgeS005G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P01AtanReduced * ((q11EdgeS005G022082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082P01AtanDown_exact : rdn q11EdgeS005G022082P01AtanRatio = q11EdgeS005G022082P01AtanDown := by
  have hBridge1 : q11EdgeS005G022082P01AtanRatio = N3.frac (73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (781192547643750000000 : Nat) := by decide +kernel
  have hInt3 : (103801069675 : Int) * 781192547643750000000 ≤ (73749672144848128697 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (73749672144848128697 : Int) * 1099511627776 < ((103801069675 : Int)+1) * 781192547643750000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082P01AtanRatio) = N3.frac (103801069675) 1099511627776 := root129_rdn_cert (103801069675 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (103801069675 : Int) * 1099511627776 = (103801069675 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082P01AtanRatio) = q11EdgeS005G022082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082P01AtanUp_exact : rup q11EdgeS005G022082P01AtanRatio = q11EdgeS005G022082P01AtanUp := by
  have hBridge1 : q11EdgeS005G022082P01AtanRatio = N3.frac (73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (781192547643750000000 : Nat) := by decide +kernel
  have hInt3 : ((103801069676 : Int)-1) * 781192547643750000000 < (73749672144848128697 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (73749672144848128697 : Int) * 1099511627776 ≤ (103801069676 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082P01AtanRatio) = N3.frac (103801069676) 1099511627776 := root129_rup_cert (103801069676 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P01AtanUp = N3.frac (25950267419) (274877906944) := by simp only [q11EdgeS005G022082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (103801069676 : Int) * 274877906944 = (25950267419 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082P01AtanRatio) = q11EdgeS005G022082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082P01AtanH0 : Rat := ((1784211056901159817066138128937689658968648524572094451819465813977460440554868612577256697147813228832996186872001799135193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G022082P01AtanH1 : Rat := ((490791133943275270834156301244888512239123399608558525575653181759245901072496093607883625257534431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G022082P01AtanH2 : Rat := ((1216683798746545391051605375493975844178708286527920812171353411881977282893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G022082P01AtanH3 : Rat := ((143692991904346226285660536765702886772149013433999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G022082P01AtanH4 : Rat := ((13201212057169853080317311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G022082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P01AtanP1 : Rat := ((10774662065674204605625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G022082P01AtanP2 : Rat := ((116093342629478717802006498081495961781640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G022082P01AtanP3 : Rat := ((1250866534907162357709315295197222275732055359673411714943603515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G022082P01AtanP4 : Rat := ((13477664202885540531263113501653041644690370689358435386068718488277129392993316650390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G022082P01AtanP5 : Rat := ((145217277220726000377873241420945543022402147465058405687882213892535238245319593919606889309677982330322265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G022082P01AtanP6 : Rat := ((1564667088150651225149182348877796268542750867914320827146437516090505303056450808839394123778295104342328087227301657199859619140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G022082P01AtanH6_exact : hsum (-q11EdgeS005G022082P01AtanDown ^ 2) 6 0 = q11EdgeS005G022082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge8 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (-10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082P01AtanH5_exact : hsum (-q11EdgeS005G022082P01AtanDown ^ 2) 5 1 = q11EdgeS005G022082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge8 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (-10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10774662065674204605625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH6)) = q11EdgeS005G022082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P01AtanDown ^ 2) 5 0 q11EdgeS005G022082P01AtanH6 q11EdgeS005G022082P01AtanH5 q11EdgeS005G022082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d705b1ba9860fa5f : q11EdgeS005G022082P01AtanH4 = N3.frac (13201212057169853080317311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanH4_exact : hsum (-q11EdgeS005G022082P01AtanDown ^ 2) 4 2 = q11EdgeS005G022082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge8 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (-10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P01AtanH4 = N3.frac (13201212057169853080317311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d705b1ba9860fa5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10774662065674204605625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10774662065674204605625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH5) = N3.frac (-10774662065674204605625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10774662065674204605625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13201212057169853080317311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH5)) = N3.frac (13201212057169853080317311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13201212057169853080317311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13201212057169853080317311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH5)) = q11EdgeS005G022082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P01AtanDown ^ 2) 4 1 q11EdgeS005G022082P01AtanH5 q11EdgeS005G022082P01AtanH4 q11EdgeS005G022082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d7a082c88c5166d8 : q11EdgeS005G022082P01AtanH3 = N3.frac (143692991904346226285660536765702886772149013433999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanH3_exact : hsum (-q11EdgeS005G022082P01AtanDown ^ 2) 3 3 = q11EdgeS005G022082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge8 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (-10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P01AtanH3 = N3.frac (143692991904346226285660536765702886772149013433999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d7a082c88c5166d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P01AtanH4 = N3.frac (13201212057169853080317311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d705b1ba9860fa5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10774662065674204605625 : Int) * (13201212057169853080317311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-142238598773308945214894524744161739112615474375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH4) = N3.frac (-142238598773308945214894524744161739112615474375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-142238598773308945214894524744161739112615474375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143692991904346226285660536765702886772149013433999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH4)) = N3.frac (143692991904346226285660536765702886772149013433999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143692991904346226285660536765702886772149013433999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143692991904346226285660536765702886772149013433999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH4)) = q11EdgeS005G022082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P01AtanDown ^ 2) 3 2 q11EdgeS005G022082P01AtanH4 q11EdgeS005G022082P01AtanH3 q11EdgeS005G022082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d5ff98fe965e6e7f : q11EdgeS005G022082P01AtanH2 = N3.frac (1216683798746545391051605375493975844178708286527920812171353411881977282893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanH2_exact : hsum (-q11EdgeS005G022082P01AtanDown ^ 2) 2 4 = q11EdgeS005G022082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge8 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (-10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P01AtanH2 = N3.frac (1216683798746545391051605375493975844178708286527920812171353411881977282893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5ff98fe965e6e7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P01AtanH3 = N3.frac (143692991904346226285660536765702886772149013433999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d7a082c88c5166d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10774662065674204605625 : Int) * (143692991904346226285660536765702886772149013433999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1548243428974989869923958504173337457947610801376625161383937122761644375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH3) = N3.frac (-1548243428974989869923958504173337457947610801376625161383937122761644375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1548243428974989869923958504173337457947610801376625161383937122761644375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216683798746545391051605375493975844178708286527920812171353411881977282893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH3)) = N3.frac (1216683798746545391051605375493975844178708286527920812171353411881977282893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216683798746545391051605375493975844178708286527920812171353411881977282893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216683798746545391051605375493975844178708286527920812171353411881977282893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH3)) = q11EdgeS005G022082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P01AtanDown ^ 2) 2 3 q11EdgeS005G022082P01AtanH3 q11EdgeS005G022082P01AtanH2 q11EdgeS005G022082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_99c550c4d654b1e7 : q11EdgeS005G022082P01AtanH1 = N3.frac (490791133943275270834156301244888512239123399608558525575653181759245901072496093607883625257534431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanH1_exact : hsum (-q11EdgeS005G022082P01AtanDown ^ 2) 1 5 = q11EdgeS005G022082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge8 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (-10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P01AtanH1 = N3.frac (490791133943275270834156301244888512239123399608558525575653181759245901072496093607883625257534431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99c550c4d654b1e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P01AtanH2 = N3.frac (1216683798746545391051605375493975844178708286527920812171353411881977282893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5ff98fe965e6e7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10774662065674204605625 : Int) * (1216683798746545391051605375493975844178708286527920812171353411881977282893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2621871354454958199093712880278026234101345055828264282113429647686855582831873447420616824814625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH2) = N3.frac (-2621871354454958199093712880278026234101345055828264282113429647686855582831873447420616824814625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2621871354454958199093712880278026234101345055828264282113429647686855582831873447420616824814625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490791133943275270834156301244888512239123399608558525575653181759245901072496093607883625257534431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH2)) = N3.frac (490791133943275270834156301244888512239123399608558525575653181759245901072496093607883625257534431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490791133943275270834156301244888512239123399608558525575653181759245901072496093607883625257534431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490791133943275270834156301244888512239123399608558525575653181759245901072496093607883625257534431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH2)) = q11EdgeS005G022082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P01AtanDown ^ 2) 1 4 q11EdgeS005G022082P01AtanH2 q11EdgeS005G022082P01AtanH1 q11EdgeS005G022082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_300855d94d79cd8f : q11EdgeS005G022082P01AtanH0 = N3.frac (1784211056901159817066138128937689658968648524572094451819465813977460440554868612577256697147813228832996186872001799135193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanH0_exact : hsum (-q11EdgeS005G022082P01AtanDown ^ 2) 0 6 = q11EdgeS005G022082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge8 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (-10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P01AtanH0 = N3.frac (1784211056901159817066138128937689658968648524572094451819465813977460440554868612577256697147813228832996186872001799135193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_300855d94d79cd8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P01AtanH1 = N3.frac (490791133943275270834156301244888512239123399608558525575653181759245901072496093607883625257534431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99c550c4d654b1e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10774662065674204605625 : Int) * (490791133943275270834156301244888512239123399608558525575653181759245901072496093607883625257534431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5288108613067835565413857260397569941837589858557442572181120105208361502802335301087532675322288352084711305112213774375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH1) = N3.frac (-5288108613067835565413857260397569941837589858557442572181120105208361502802335301087532675322288352084711305112213774375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5288108613067835565413857260397569941837589858557442572181120105208361502802335301087532675322288352084711305112213774375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784211056901159817066138128937689658968648524572094451819465813977460440554868612577256697147813228832996186872001799135193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH1)) = N3.frac (1784211056901159817066138128937689658968648524572094451819465813977460440554868612577256697147813228832996186872001799135193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784211056901159817066138128937689658968648524572094451819465813977460440554868612577256697147813228832996186872001799135193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784211056901159817066138128937689658968648524572094451819465813977460440554868612577256697147813228832996186872001799135193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P01AtanDown ^ 2)) * q11EdgeS005G022082P01AtanH1)) = q11EdgeS005G022082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P01AtanDown ^ 2) 0 5 q11EdgeS005G022082P01AtanH1 q11EdgeS005G022082P01AtanH0 q11EdgeS005G022082P01AtanH1_exact hBridge33
theorem q11EdgeS005G022082P01AtanP0_exact : (q11EdgeS005G022082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G022082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1398390b07ba46a7 : q11EdgeS005G022082P01AtanP1 = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanP1_exact : (q11EdgeS005G022082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G022082P01AtanP1 = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1398390b07ba46a7
  have hBridge2 : q11EdgeS005G022082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge10 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10774662065674204605625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P01AtanP0 * (q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10774662065674204605625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10774662065674204605625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P01AtanP0 * (q11EdgeS005G022082P01AtanDown ^ 2)) = q11EdgeS005G022082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01AtanDown ^ 2) 0 q11EdgeS005G022082P01AtanP0 q11EdgeS005G022082P01AtanP1 q11EdgeS005G022082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0085704470d66bb8 : q11EdgeS005G022082P01AtanP2 = N3.frac (116093342629478717802006498081495961781640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanP2_exact : (q11EdgeS005G022082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G022082P01AtanP2 = N3.frac (116093342629478717802006498081495961781640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0085704470d66bb8
  have hBridge2 : q11EdgeS005G022082P01AtanP1 = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1398390b07ba46a7
  have hBridge3 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge10 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10774662065674204605625 : Int) * (10774662065674204605625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (116093342629478717802006498081495961781640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P01AtanP1 * (q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (116093342629478717802006498081495961781640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116093342629478717802006498081495961781640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (116093342629478717802006498081495961781640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P01AtanP1 * (q11EdgeS005G022082P01AtanDown ^ 2)) = q11EdgeS005G022082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01AtanDown ^ 2) 1 q11EdgeS005G022082P01AtanP1 q11EdgeS005G022082P01AtanP2 q11EdgeS005G022082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b6dbdbbafc211631 : q11EdgeS005G022082P01AtanP3 = N3.frac (1250866534907162357709315295197222275732055359673411714943603515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanP3_exact : (q11EdgeS005G022082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G022082P01AtanP3 = N3.frac (1250866534907162357709315295197222275732055359673411714943603515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6dbdbbafc211631
  have hBridge2 : q11EdgeS005G022082P01AtanP2 = N3.frac (116093342629478717802006498081495961781640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0085704470d66bb8
  have hBridge3 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge10 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116093342629478717802006498081495961781640625 : Int) * (10774662065674204605625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1250866534907162357709315295197222275732055359673411714943603515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P01AtanP2 * (q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (1250866534907162357709315295197222275732055359673411714943603515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1250866534907162357709315295197222275732055359673411714943603515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1250866534907162357709315295197222275732055359673411714943603515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P01AtanP2 * (q11EdgeS005G022082P01AtanDown ^ 2)) = q11EdgeS005G022082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01AtanDown ^ 2) 2 q11EdgeS005G022082P01AtanP2 q11EdgeS005G022082P01AtanP3 q11EdgeS005G022082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0b21175d3fb61fc8 : q11EdgeS005G022082P01AtanP4 = N3.frac (13477664202885540531263113501653041644690370689358435386068718488277129392993316650390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanP4_exact : (q11EdgeS005G022082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G022082P01AtanP4 = N3.frac (13477664202885540531263113501653041644690370689358435386068718488277129392993316650390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0b21175d3fb61fc8
  have hBridge2 : q11EdgeS005G022082P01AtanP3 = N3.frac (1250866534907162357709315295197222275732055359673411714943603515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6dbdbbafc211631
  have hBridge3 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge10 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1250866534907162357709315295197222275732055359673411714943603515625 : Int) * (10774662065674204605625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13477664202885540531263113501653041644690370689358435386068718488277129392993316650390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P01AtanP3 * (q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (13477664202885540531263113501653041644690370689358435386068718488277129392993316650390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13477664202885540531263113501653041644690370689358435386068718488277129392993316650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13477664202885540531263113501653041644690370689358435386068718488277129392993316650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P01AtanP3 * (q11EdgeS005G022082P01AtanDown ^ 2)) = q11EdgeS005G022082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01AtanDown ^ 2) 3 q11EdgeS005G022082P01AtanP3 q11EdgeS005G022082P01AtanP4 q11EdgeS005G022082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9c405b53838cb564 : q11EdgeS005G022082P01AtanP5 = N3.frac (145217277220726000377873241420945543022402147465058405687882213892535238245319593919606889309677982330322265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanP5_exact : (q11EdgeS005G022082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G022082P01AtanP5 = N3.frac (145217277220726000377873241420945543022402147465058405687882213892535238245319593919606889309677982330322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c405b53838cb564
  have hBridge2 : q11EdgeS005G022082P01AtanP4 = N3.frac (13477664202885540531263113501653041644690370689358435386068718488277129392993316650390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0b21175d3fb61fc8
  have hBridge3 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge10 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13477664202885540531263113501653041644690370689358435386068718488277129392993316650390625 : Int) * (10774662065674204605625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (145217277220726000377873241420945543022402147465058405687882213892535238245319593919606889309677982330322265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P01AtanP4 * (q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (145217277220726000377873241420945543022402147465058405687882213892535238245319593919606889309677982330322265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145217277220726000377873241420945543022402147465058405687882213892535238245319593919606889309677982330322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (145217277220726000377873241420945543022402147465058405687882213892535238245319593919606889309677982330322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P01AtanP4 * (q11EdgeS005G022082P01AtanDown ^ 2)) = q11EdgeS005G022082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01AtanDown ^ 2) 4 q11EdgeS005G022082P01AtanP4 q11EdgeS005G022082P01AtanP5 q11EdgeS005G022082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad1b339ec4dfb327 : q11EdgeS005G022082P01AtanP6 = N3.frac (1564667088150651225149182348877796268542750867914320827146437516090505303056450808839394123778295104342328087227301657199859619140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanP6_exact : (q11EdgeS005G022082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G022082P01AtanP6 = N3.frac (1564667088150651225149182348877796268542750867914320827146437516090505303056450808839394123778295104342328087227301657199859619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad1b339ec4dfb327
  have hBridge2 : q11EdgeS005G022082P01AtanP5 = N3.frac (145217277220726000377873241420945543022402147465058405687882213892535238245319593919606889309677982330322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c405b53838cb564
  have hBridge3 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103801069675 : Int) * (103801069675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10774662065674204605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P01AtanDown ^ 2) = (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanDown) := pow_two q11EdgeS005G022082P01AtanDown
  have hBridge10 : (q11EdgeS005G022082P01AtanDown ^ 2) = N3.frac (10774662065674204605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145217277220726000377873241420945543022402147465058405687882213892535238245319593919606889309677982330322265625 : Int) * (10774662065674204605625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1564667088150651225149182348877796268542750867914320827146437516090505303056450808839394123778295104342328087227301657199859619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P01AtanP5 * (q11EdgeS005G022082P01AtanDown ^ 2)) = N3.frac (1564667088150651225149182348877796268542750867914320827146437516090505303056450808839394123778295104342328087227301657199859619140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1564667088150651225149182348877796268542750867914320827146437516090505303056450808839394123778295104342328087227301657199859619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1564667088150651225149182348877796268542750867914320827146437516090505303056450808839394123778295104342328087227301657199859619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P01AtanP5 * (q11EdgeS005G022082P01AtanDown ^ 2)) = q11EdgeS005G022082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P01AtanDown ^ 2) 5 q11EdgeS005G022082P01AtanP5 q11EdgeS005G022082P01AtanP6 q11EdgeS005G022082P01AtanP5_exact hBridge19
def q11EdgeS005G022082P01AtanSeries : QI := ⟨((2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Rat) / (9009 * 2 ^ 520)), ((2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G022082P01AtanShifted : QI := ⟨((2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Rat) / (9009 * 2 ^ 520)), ((2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G022082P01AtanPositive : QI := ⟨((2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Rat) / (9009 * 2 ^ 520)), ((2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G022082P01AtanValue : QI := ⟨((-103494329477 : Rat) / 1099511627776), ((-103494329475 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_66dd89abeebfc62f : q11EdgeS005G022082P01AtanSeries.lo = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de86a689a7c5bf63 : q11EdgeS005G022082P01AtanSeries.hi = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanSeries_exact : atser q11EdgeS005G022082P01AtanRatio = q11EdgeS005G022082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082P01AtanRatio q11EdgeS005G022082P01AtanDown q11EdgeS005G022082P01AtanUp q11EdgeS005G022082P01AtanH0 q11EdgeS005G022082P01AtanP6 q11EdgeS005G022082P01AtanSeries
    q11EdgeS005G022082P01AtanDown_exact q11EdgeS005G022082P01AtanUp_exact q11EdgeS005G022082P01AtanH0_exact q11EdgeS005G022082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P01AtanDown = N3.frac (103801069675) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P01AtanUp = N3.frac (25950267419) (274877906944) := by simp only [q11EdgeS005G022082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P01AtanH0 = N3.frac (1784211056901159817066138128937689658968648524572094451819465813977460440554868612577256697147813228832996186872001799135193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_300855d94d79cd8f
  have hBridge7 : q11EdgeS005G022082P01AtanP6 = N3.frac (1564667088150651225149182348877796268542750867914320827146437516090505303056450808839394123778295104342328087227301657199859619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad1b339ec4dfb327
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (103801069675 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G022082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (103801069675 : Int) * (1784211056901159817066138128937689658968648524572094451819465813977460440554868612577256697147813228832996186872001799135193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (185203016232302679759592458005035258024131674139693925753993301477954960069592112514602403741000534739980556132509979058757523337572275 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanH0) = N3.frac (185203016232302679759592458005035258024131674139693925753993301477954960069592112514602403741000534739980556132509979058757523337572275) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (103801069675 : Int) * (1564667088150651225149182348877796268542750867914320827146437516090505303056450808839394123778295104342328087227301657199859619140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (162414117435305114718334389265144288531461093556541138108930992035744474568519640866548055327096384378549392833990616881245593726634979248046875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanP6) = N3.frac (162414117435305114718334389265144288531461093556541138108930992035744474568519640866548055327096384378549392833990616881245593726634979248046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (162414117435305114718334389265144288531461093556541138108930992035744474568519640866548055327096384378549392833990616881245593726634979248046875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (162414117435305114718334389265144288531461093556541138108930992035744474568519640866548055327096384378549392833990616881245593726634979248046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanP6) / (13 : Rat)) = N3.frac (162414117435305114718334389265144288531461093556541138108930992035744474568519640866548055327096384378549392833990616881245593726634979248046875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((185203016232302679759592458005035258024131674139693925753993301477954960069592112514602403741000534739980556132509979058757523337572275 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (162414117435305114718334389265144288531461093556541138108930992035744474568519640866548055327096384378549392833990616881245593726634979248046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanH0) - ((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanP6) / (13 : Rat))) = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((185203016232302679759592458005035258024131674139693925753993301477954960069592112514602403741000534739980556132509979058757523337572275 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (162414117435305114718334389265144288531461093556541138108930992035744474568519640866548055327096384378549392833990616881245593726634979248046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2910657206518706402238174400447320733219125059350535214441128576746934887719997341706947328016873511181085937704751140160125478180165404627053486577414651799575 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanH0) + ((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanP6) / (13 : Rat))) = N3.frac (2910657206518706402238174400447320733219125059350535214441128576746934887719997341706947328016873511181085937704751140160125478180165404627053486577414651799575) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((25950267419 : Int) * 1099511627776 - (103801069675 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082P01AtanUp - q11EdgeS005G022082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2910657206518706402238174400447320733219125059350535214441128576746934887719997341706947328016873511181085937704751140160125478180165404627053486577414651799575 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanH0) + ((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P01AtanUp - q11EdgeS005G022082P01AtanDown)) = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G022082P01AtanSeries.lo = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66dd89abeebfc62f
  have hBridge52 : q11EdgeS005G022082P01AtanSeries.hi = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de86a689a7c5bf63
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanH0) - ((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanP6) / (13 : Rat))) = q11EdgeS005G022082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanH0) + ((q11EdgeS005G022082P01AtanDown * q11EdgeS005G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P01AtanUp - q11EdgeS005G022082P01AtanDown)) = q11EdgeS005G022082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_85caa7383ad6c914 : q11EdgeS005G022082P01AtanShifted.lo = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1bab5b35ee55a9cb : q11EdgeS005G022082P01AtanShifted.hi = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanShifted_exact : atanS q11EdgeS005G022082P01AtanReduced = q11EdgeS005G022082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082P01AtanReduced q11EdgeS005G022082P01AtanRatio q11EdgeS005G022082P01AtanIndex q11EdgeS005G022082P01AtanSeries q11EdgeS005G022082P01AtanShifted
    q11EdgeS005G022082P01AtanIndex_exact q11EdgeS005G022082P01AtanRatio_exact q11EdgeS005G022082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P01AtanSeries.lo = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66dd89abeebfc62f
  have hBridge5 : q11EdgeS005G022082P01AtanSeries.hi = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de86a689a7c5bf63
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G022082P01AtanSeries.lo) = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G022082P01AtanSeries.hi) = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G022082P01AtanShifted.lo = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85caa7383ad6c914
  have hBridge17 : q11EdgeS005G022082P01AtanShifted.hi = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bab5b35ee55a9cb
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G022082P01AtanSeries.lo) = q11EdgeS005G022082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G022082P01AtanSeries.hi) = q11EdgeS005G022082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G022082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2e600e8ea522b682 : q11EdgeS005G022082P01AtanPositive.lo = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_210f2ae0d8243a8f : q11EdgeS005G022082P01AtanPositive.hi = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P01AtanPositive_exact : atanP q11EdgeS005G022082P01AtanMagnitude = q11EdgeS005G022082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082P01AtanMagnitude q11EdgeS005G022082P01AtanReduced q11EdgeS005G022082P01AtanShifted q11EdgeS005G022082P01AtanPositive
    q11EdgeS005G022082P01AtanReduced_exact q11EdgeS005G022082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P01AtanMagnitude = N3.frac (73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (73749672144848128697 : Int) * 1 ≤ (1 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P01AtanShifted.lo = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85caa7383ad6c914
  have hBridge10 : q11EdgeS005G022082P01AtanShifted.hi = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bab5b35ee55a9cb
  have hBridge11 : q11EdgeS005G022082P01AtanPositive.lo = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e600e8ea522b682
  have hBridge12 : q11EdgeS005G022082P01AtanPositive.hi = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_210f2ae0d8243a8f
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt15 : (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G022082P01AtanShifted.lo = q11EdgeS005G022082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G022082P01AtanShifted.hi = q11EdgeS005G022082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G022082P01AtanValue_exact : atanI q11EdgeS005G022082P01AtanArgument = q11EdgeS005G022082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082P01AtanArgument q11EdgeS005G022082P01AtanMagnitude q11EdgeS005G022082P01AtanPositive q11EdgeS005G022082P01AtanValue
    q11EdgeS005G022082P01AtanMagnitude_exact q11EdgeS005G022082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P01AtanArgument = N3.frac (-73749672144848128697) (781192547643750000000) := by simp only [q11EdgeS005G022082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-73749672144848128697 : Int) * 1 < (0 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P01AtanPositive.lo = N3.frac (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e600e8ea522b682
  have hBridge10 : q11EdgeS005G022082P01AtanPositive.hi = N3.frac (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_210f2ae0d8243a8f
  have hBridge11 : (-q11EdgeS005G022082P01AtanPositive.hi) = N3.frac (-2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159) (((9009 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((9009 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (-103494329477 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) ≤ (-2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7718825498895046189587711286623000232792050143312033987856621339698641232270962902742790364271330680316826682868980575018342710176576136596285950905917462544384 rfl
  have hInt14 : (-2910657206546830234927971174459837542662331694599024335108397301845025032769262315701974596488537348863584936872930020982598230445830495439948194739739019995159 : Int) * 1099511627776 < ((-103494329477 : Int)+1) * ((9009 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23203655561163285271548260862839135514398121166183485228760739312202638037343778784043279537088191362578404551793944950009873284768147485457453759531410312396799 rfl
  have hBridge15 : (rdn (-q11EdgeS005G022082P01AtanPositive.hi)) = N3.frac (-103494329477) 1099511627776 := root129_rdn_cert (-103494329477 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G022082P01AtanPositive.lo) = N3.frac (-2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825) (((9009 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((9009 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt18 : ((-103494329475 : Int)-1) * ((9009 * 2 ^ 520 : Nat) : Int) < (-2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7966332126835287511778182811111063330151882510363690270446900600957316828574402482430856348600699432755703070103209820190228806137868936596285950905917462544383 rfl
  have hInt19 : (-2910657206518481296271409067558321121755603569366630609365459210729515909365035799865195359794632475576402582116002470701657567185167998234148370496176858830825 : Int) * 1099511627776 ≤ (-103494329475 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22956148933223043949357789338351072417038288799131828946170460050943962441040339204355213552758822610139528164559715704837987188806854685457453759531410312396800 rfl
  have hBridge20 : (rup (-q11EdgeS005G022082P01AtanPositive.lo)) = N3.frac (-103494329475) 1099511627776 := root129_rup_cert (-103494329475 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G022082P01AtanValue.lo = N3.frac (-103494329477) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G022082P01AtanValue.hi = N3.frac (-103494329475) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-103494329477 : Int) * 1099511627776 = (-103494329477 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G022082P01AtanPositive.hi)) = q11EdgeS005G022082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-103494329475 : Int) * 1099511627776 = (-103494329475 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G022082P01AtanPositive.lo)) = q11EdgeS005G022082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G022082P01 : EV := ⟨⟨((12710134499 : Rat) / 1099511627776), ((12710134503 : Rat) / 1099511627776)⟩, ⟨((-38008738499 : Rat) / 274877906944), ((-152034953981 : Rat) / 1099511627776)⟩, ⟨((-103494329477 : Rat) / 1099511627776), ((-103494329475 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G022082P01AtU_exact : edge q11EdgeS005G022082P01U q11EdgeS005G022082Y = q11EdgeS005G022082P01 := by
  refine q11Edge082_exact q11EdgeS005G022082P01U q11EdgeS005G022082Y q11EdgeS005G022082P01LogArgument q11EdgeS005G022082P01AtanArgument q11EdgeS005G022082P01LogValue q11EdgeS005G022082P01AtanValue q11EdgeS005G022082P01
    q11EdgeS005G022082P01LogArgument_exact q11EdgeS005G022082P01AtanArgument_exact q11EdgeS005G022082P01LogValue_exact q11EdgeS005G022082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P01U = N3.frac (-73749672144848128697) (901025175447159422500) := by simp only [q11EdgeS005G022082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (901025175447159422500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-73749672144848128697 : Int) * 1 < (0 : Int) * 901025175447159422500 := by decide +kernel
  have hBridge19 : q11EdgeS005G022082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082P01LogValue.lo = N3.frac (-38008738499) (137438953472) := by simp only [q11EdgeS005G022082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082P01LogValue.hi = N3.frac (-152034953981) (549755813888) := by simp only [q11EdgeS005G022082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-38008738499 : Int) * (274877906944 : Int) = (-38008738499 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.lo) = N3.frac (-38008738499) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-152034953981 : Int) * (1099511627776 : Int) = (-152034953981 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.hi) = N3.frac (-152034953981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082P01AtanValue.lo = N3.frac (-103494329477) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082P01AtanValue.hi = N3.frac (-103494329475) (1099511627776) := by simp only [q11EdgeS005G022082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-152034953981 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1251546581757 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1251546581757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-73749672144848128697 : Int) * (-1251546581757 : Int) * (990687657323062245308351119360000 : Int) = (92301150078584114048628368380629 : Int) * 901025175447159422500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.hi) - (1 : Rat))) = N3.frac (92301150078584114048628368380629) (990687657323062245308351119360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (-103494329477 : Int) * (12383595716538278066354388992 : Int) = (-1010612486385241031497734375 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082P01AtanValue.lo) = N3.frac (-1010612486385241031497734375) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((92301150078584114048628368380629 : Int) * 12383595716538278066354388992 + (-1010612486385241031497734375 : Int) * 990687657323062245308351119360000) * (990687657323062245308351119360000 : Int) = (11452151167764831528809618380629 : Int) * 990687657323062245308351119360000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P01AtanValue.lo)) = N3.frac (11452151167764831528809618380629) (990687657323062245308351119360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-38008738499 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-312886645443 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.lo) - (1 : Rat)) = N3.frac (-312886645443) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (247671914330765561327087779840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-73749672144848128697 : Int) * (-312886645443 : Int) * (247671914330765561327087779840000 : Int) = (23075287519922589782700272577771 : Int) * 901025175447159422500 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.lo) - (1 : Rat))) = N3.frac (23075287519922589782700272577771) (247671914330765561327087779840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (-103494329475 : Int) * (12383595716538278066354388992 : Int) = (-1010612486365711217806640625 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082P01AtanValue.hi) = N3.frac (-1010612486365711217806640625) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (247671914330765561327087779840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (247671914330765561327087779840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((23075287519922589782700272577771 : Int) * 12383595716538278066354388992 + (-1010612486365711217806640625 : Int) * 247671914330765561327087779840000) * (247671914330765561327087779840000 : Int) = (2863037792608365426567460077771 : Int) * 247671914330765561327087779840000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P01AtanValue.hi)) = N3.frac (2863037792608365426567460077771) (247671914330765561327087779840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (990687657323062245308351119360000 : Nat) := by decide +kernel
  have hInt79 : (12710134499 : Int) * 990687657323062245308351119360000 ≤ (11452151167764831528809618380629 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (11452151167764831528809618380629 : Int) * 1099511627776 < ((12710134499 : Int)+1) * 990687657323062245308351119360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P01AtanValue.lo))) = N3.frac (12710134499) 1099511627776 := root129_rdn_cert (12710134499 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (247671914330765561327087779840000 : Nat) := by decide +kernel
  have hInt83 : ((12710134503 : Int)-1) * 247671914330765561327087779840000 < (2863037792608365426567460077771 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2863037792608365426567460077771 : Int) * 1099511627776 ≤ (12710134503 : Int) * 247671914330765561327087779840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P01AtanValue.hi))) = N3.frac (12710134503) 1099511627776 := root129_rup_cert (12710134503 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082P01.g.lo = N3.frac (12710134499) (1099511627776) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (12710134499 : Int) * 1099511627776 = (12710134499 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P01AtanValue.lo))) = q11EdgeS005G022082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082P01.g.hi = N3.frac (12710134503) (1099511627776) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12710134503 : Int) * 1099511627776 = (12710134503 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P01AtanValue.hi))) = q11EdgeS005G022082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082P01.l.lo = N3.frac (-38008738499) (274877906944) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-38008738499 : Int) * 274877906944 = (-38008738499 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.lo) = q11EdgeS005G022082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082P01.l.hi = N3.frac (-152034953981) (1099511627776) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-152034953981 : Int) * 1099511627776 = (-152034953981 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P01LogValue.hi) = q11EdgeS005G022082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082P01.a.lo = N3.frac (-103494329477) (1099511627776) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-103494329477 : Int) * 1099511627776 = (-103494329477 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082P01AtanValue.lo = q11EdgeS005G022082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082P01.a.hi = N3.frac (-103494329475) (1099511627776) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-103494329475 : Int) * 1099511627776 = (-103494329475 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082P01AtanValue.hi = q11EdgeS005G022082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082P01_exact : edge (q11EdgeS005G022082X - pinnedEdge 1) q11EdgeS005G022082Y = q11EdgeS005G022082P01 := by
  rw [q11EdgeS005G022082P01U_exact]
  exact q11EdgeS005G022082P01AtU_exact

end Li2Lean.P0.Q11Data
end
