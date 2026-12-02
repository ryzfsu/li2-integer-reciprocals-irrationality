/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G031.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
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
def q11EdgeS003G031082P00U : Rat := ((2676336294126444366471 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082P00LogArgument : Rat := ((7476670230783685553012961174760252548993841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082P00AtanArgument : Rat := ((2676336294126444366471 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082P00U_exact : q11EdgeS003G031082X - pinnedEdge 0 = q11EdgeS003G031082P00U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 32 - (8 : Int) * 1297885322022877645000) * (1297885322022877645000 : Int) = (2676336294126444366471 : Int) * 1297885322022877645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G031082X - pinnedEdge 0) = N3.frac (2676336294126444366471) (1297885322022877645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082P00U = N3.frac (2676336294126444366471) (1297885322022877645000) := rfl
  have hInt9 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2676336294126444366471 : Int) * 1297885322022877645000 = (2676336294126444366471 : Int) * 1297885322022877645000 := rfl
  have hBridge12 : (q11EdgeS003G031082X - pinnedEdge 0) = q11EdgeS003G031082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082P00LogArgument_exact : q11EdgeS003G031082P00U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082P00LogArgument := by
  have hBridge1 : q11EdgeS003G031082P00U = N3.frac (2676336294126444366471) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2676336294126444366471 : Int) * (2676336294126444366471 : Int) * (1684506309122428803295376766640746025000000 : Int) = (7162775959258469730332336174760252548993841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082P00U * q11EdgeS003G031082P00U) = N3.frac (7162775959258469730332336174760252548993841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00U ^ 2) = (q11EdgeS003G031082P00U * q11EdgeS003G031082P00U) := pow_two q11EdgeS003G031082P00U
  have hBridge8 : (q11EdgeS003G031082P00U ^ 2) = N3.frac (7162775959258469730332336174760252548993841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt10 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112052536165000000 : Int) * (112052536165000000 : Int) * (67380252364897152131815070665629841 : Int) = (12555770861008632907225000000000000 : Int) * 259577064404575529 * 259577064404575529 := rfl
  have hBridge14 : (q11EdgeS003G031082Y * q11EdgeS003G031082Y) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G031082Y ^ 2) = (q11EdgeS003G031082Y * q11EdgeS003G031082Y) := pow_two q11EdgeS003G031082Y
  have hBridge16 : (q11EdgeS003G031082Y ^ 2) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := hBridge15.trans hBridge14
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7162775959258469730332336174760252548993841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (7476670230783685553012961174760252548993841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082P00U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (7476670230783685553012961174760252548993841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082P00LogArgument = N3.frac (7476670230783685553012961174760252548993841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7476670230783685553012961174760252548993841 : Int) * 1684506309122428803295376766640746025000000 = (7476670230783685553012961174760252548993841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082P00U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082P00AtanArgument_exact : q11EdgeS003G031082P00U / q11EdgeS003G031082Y = q11EdgeS003G031082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G031082P00U = N3.frac (2676336294126444366471) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2676336294126444366471 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (2676336294126444366471 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082P00U / q11EdgeS003G031082Y) = N3.frac (2676336294126444366471) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082P00AtanArgument = N3.frac (2676336294126444366471) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2676336294126444366471 : Int) * 560262680825000000000 = (2676336294126444366471 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082P00U / q11EdgeS003G031082Y) = q11EdgeS003G031082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082P00LogK : Int := 2
def q11EdgeS003G031082P00LogDown : Rat := ((610021895679 : Rat) / 549755813888)
def q11EdgeS003G031082P00LogUp : Rat := ((1220043791359 : Rat) / 1099511627776)
def q11EdgeS003G031082P00LogY : Rat := ((60266081791 : Rat) / 1159777709567)
theorem q11EdgeS003G031082P00LogK_exact : logRed q11EdgeS003G031082P00LogArgument = q11EdgeS003G031082P00LogK := by
  have hBridge1 : q11EdgeS003G031082P00LogArgument = N3.frac (7476670230783685553012961174760252548993841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (719576000901413530646221055551293621807761 : Int) * 7476670230783685553012961174760252548993841 + (-3193833371588135635824857637978706589834323 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082P00LogArgument.num = (7476670230783685553012961174760252548993841 : Int) ∧ q11EdgeS003G031082P00LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (719576000901413530646221055551293621807761) (-3193833371588135635824857637978706589834323) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7476670230783685553012961174760252548993841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7476670230783685553012961174760252548993841 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7476670230783685553012961174760252548993841 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1684506309122428803295376766640746025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1684506309122428803295376766640746025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1684506309122428803295376766640746025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6738025236489715213181507066562984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7476670230783685553012961174760252548993841 : Int) * 1 * (6738025236489715213181507066562984100000000 : Int) = (7476670230783685553012961174760252548993841 : Int) * 1684506309122428803295376766640746025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082P00LogArgument / pow2z (2 : Int)) = N3.frac (7476670230783685553012961174760252548993841) (6738025236489715213181507066562984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (6738025236489715213181507066562984100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6738025236489715213181507066562984099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7476670230783685553012961174760252548993841 : Int) * 3 ≤ (4 : Int) * 6738025236489715213181507066562984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4522090253607804193687144741971178753018477 rfl
  have hBridge42 : (q11EdgeS003G031082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6738025236489715213181507066562984100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6738025236489715213181507066562984099999999 rfl
  have hInt45 : (2 : Int) * 6738025236489715213181507066562984100000000 ≤ (7476670230783685553012961174760252548993841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8953960219371626232675869391154789446981523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G031082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G031082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7476670230783685553012961174760252548993841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G031082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G031082P00LogDown_exact : rdn (q11EdgeS003G031082P00LogArgument / pow2z q11EdgeS003G031082P00LogK) = q11EdgeS003G031082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G031082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P00LogArgument = N3.frac (7476670230783685553012961174760252548993841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6738025236489715213181507066562984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7476670230783685553012961174760252548993841 : Int) * 1 * (6738025236489715213181507066562984100000000 : Int) = (7476670230783685553012961174760252548993841 : Int) * 1684506309122428803295376766640746025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P00LogArgument / pow2z q11EdgeS003G031082P00LogK) = N3.frac (7476670230783685553012961174760252548993841) (6738025236489715213181507066562984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6738025236489715213181507066562984100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1220043791358 : Int) * 6738025236489715213181507066562984100000000 ≤ (7476670230783685553012961174760252548993841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 534970674158583584762495222799901108527616 rfl
  have hInt18 : (7476670230783685553012961174760252548993841 : Int) * 1099511627776 < ((1220043791358 : Int)+1) * 6738025236489715213181507066562984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6203054562331131628419011843763082991472383 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082P00LogArgument / pow2z q11EdgeS003G031082P00LogK)) = N3.frac (1220043791358) 1099511627776 := root129_rdn_cert (1220043791358 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P00LogDown = N3.frac (610021895679) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1220043791358 : Int) * 549755813888 = (610021895679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082P00LogArgument / pow2z q11EdgeS003G031082P00LogK)) = q11EdgeS003G031082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P00LogUp_exact : rup (q11EdgeS003G031082P00LogArgument / pow2z q11EdgeS003G031082P00LogK) = q11EdgeS003G031082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G031082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P00LogArgument = N3.frac (7476670230783685553012961174760252548993841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6738025236489715213181507066562984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7476670230783685553012961174760252548993841 : Int) * 1 * (6738025236489715213181507066562984100000000 : Int) = (7476670230783685553012961174760252548993841 : Int) * 1684506309122428803295376766640746025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P00LogArgument / pow2z q11EdgeS003G031082P00LogK) = N3.frac (7476670230783685553012961174760252548993841) (6738025236489715213181507066562984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6738025236489715213181507066562984100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1220043791359 : Int)-1) * 6738025236489715213181507066562984100000000 < (7476670230783685553012961174760252548993841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 534970674158583584762495222799901108527615 rfl
  have hInt18 : (7476670230783685553012961174760252548993841 : Int) * 1099511627776 ≤ (1220043791359 : Int) * 6738025236489715213181507066562984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6203054562331131628419011843763082991472384 rfl
  have hBridge19 : (rup (q11EdgeS003G031082P00LogArgument / pow2z q11EdgeS003G031082P00LogK)) = N3.frac (1220043791359) 1099511627776 := root129_rup_cert (1220043791359 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P00LogUp = N3.frac (1220043791359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1220043791359 : Int) * 1099511627776 = (1220043791359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082P00LogArgument / pow2z q11EdgeS003G031082P00LogK)) = q11EdgeS003G031082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P00LogY_exact : logCoordinate q11EdgeS003G031082P00LogDown = q11EdgeS003G031082P00LogY := by
  have hBridge1 : q11EdgeS003G031082P00LogDown = N3.frac (610021895679) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((610021895679 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (60266081791 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082P00LogDown - (1 : Rat)) = N3.frac (60266081791) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((610021895679 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1159777709567 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082P00LogDown + (1 : Rat)) = N3.frac (1159777709567) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60266081791 : Int) * 549755813888 * (1159777709567 : Int) = (60266081791 : Int) * 549755813888 * (1159777709567 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082P00LogDown - (1 : Rat)) / (q11EdgeS003G031082P00LogDown + (1 : Rat))) = N3.frac (60266081791) (1159777709567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082P00LogDown = ((q11EdgeS003G031082P00LogDown - (1 : Rat)) / (q11EdgeS003G031082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082P00LogDown = N3.frac (60266081791) (1159777709567) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt23 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60266081791 : Int) * 1159777709567 = (60266081791 : Int) * 1159777709567 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082P00LogDown = q11EdgeS003G031082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082P00LogH0 : Rat := ((15270110046100637133846918527937133656607758211415017106999076857707627218469091392734792967021153315091440227306694727436652 : Rat) / 15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785)
def q11EdgeS003G031082P00LogH1 : Rat := ((3786905283170436772615096239155309123142784039555874716494507024260760578068902741807363188025179107 : Rat) / 11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065)
def q11EdgeS003G031082P00LogH2 : Rat := ((1689741862418590159659453765599714262496952386329761501206366302202159204192 : Rat) / 8432411350573597973562777839861394673622438537549422603986132045188277000585)
def q11EdgeS003G031082P00LogH3 : Rat := ((179492937909295608363090471980277315333481186277615 : Rat) / 1253811545840212765608421597016045759527779250268853)
def q11EdgeS003G031082P00LogH4 : Rat := ((14828615697223198152511508 : Rat) / 133163349225239183729421411)
def q11EdgeS003G031082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P00LogP1 : Rat := ((3632000614439501767681 : Rat) / 1345084335608476603327489)
def q11EdgeS003G031082P00LogP2 : Rat := ((13191428463288918376336116516062723696117761 : Rat) / 1809251869899296920069872434366588397586983045121)
def q11EdgeS003G031082P00LogP3 : Rat := ((47911276284000084130101595298133600935824403663020495836639882241 : Rat) / 2433596349371889747059964744548743051550487312424075787586185294426631169)
def q11EdgeS003G031082P00LogP4 : Rat := ((174013784902069034555251459957933117968593004511670951222175695368136025226343179653121 : Rat) / 3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641)
def q11EdgeS003G031082P00LogP5 : Rat := ((632018173685258029440381169652935586945831820348862194328236367250111945138649064603882814601378831908582401 : Rat) / 4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449)
def q11EdgeS003G031082P00LogP6 : Rat := ((2295490395161788910217082666643146481954603099981329537039804763893868492049921814705397607941979747812057666305351146234347182081 : Rat) / 5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561)
theorem q11EdgeS003G031082P00LogH6_exact : hsum (q11EdgeS003G031082P00LogY ^ 2) 6 0 = q11EdgeS003G031082P00LogH6 := by
  have hBridge1 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt2 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge6 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge8 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082P00LogH5_exact : hsum (q11EdgeS003G031082P00LogY ^ 2) 5 1 = q11EdgeS003G031082P00LogH5 := by
  have hBridge1 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt2 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge6 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge8 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3632000614439501767681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1345084335608476603327489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH6)) = q11EdgeS003G031082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 5 0 q11EdgeS003G031082P00LogH6 q11EdgeS003G031082P00LogH5 q11EdgeS003G031082P00LogH6_exact hBridge32
theorem q11EdgeS003G031082P00LogH4_exact : hsum (q11EdgeS003G031082P00LogY ^ 2) 4 2 = q11EdgeS003G031082P00LogH4 := by
  have hBridge1 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt2 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge6 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge8 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P00LogH4 = N3.frac (14828615697223198152511508) (133163349225239183729421411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14795927691693242636602379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3632000614439501767681 : Int) * (1 : Int) * (14795927691693242636602379 : Int) = (3632000614439501767681 : Int) * 1345084335608476603327489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH5) = N3.frac (3632000614439501767681) (14795927691693242636602379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14795927691693242636602379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133163349225239183729421411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14795927691693242636602379 + (3632000614439501767681 : Int) * 9) * (133163349225239183729421411 : Int) = (14828615697223198152511508 : Int) * 9 * 14795927691693242636602379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH5)) = N3.frac (14828615697223198152511508) (133163349225239183729421411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133163349225239183729421411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133163349225239183729421411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14828615697223198152511508 : Int) * 133163349225239183729421411 = (14828615697223198152511508 : Int) * 133163349225239183729421411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH5)) = q11EdgeS003G031082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 4 1 q11EdgeS003G031082P00LogH5 q11EdgeS003G031082P00LogH4 q11EdgeS003G031082P00LogH5_exact hBridge32
theorem q11EdgeS003G031082P00LogH3_exact : hsum (q11EdgeS003G031082P00LogY ^ 2) 3 3 = q11EdgeS003G031082P00LogH3 := by
  have hBridge1 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt2 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge6 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge8 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P00LogH3 = N3.frac (179492937909295608363090471980277315333481186277615) (1253811545840212765608421597016045759527779250268853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P00LogH4 = N3.frac (14828615697223198152511508) (133163349225239183729421411) := rfl
  have hInt19 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133163349225239183729421411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (179115935120030395086917371002292251361111321466979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3632000614439501767681 : Int) * (14828615697223198152511508 : Int) * (179115935120030395086917371002292251361111321466979 : Int) = (53857541323601896596157282569294853195694972948 : Int) * 1345084335608476603327489 * 133163349225239183729421411 := rfl
  have hBridge23 : ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH4) = N3.frac (53857541323601896596157282569294853195694972948) (179115935120030395086917371002292251361111321466979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179115935120030395086917371002292251361111321466979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1253811545840212765608421597016045759527779250268853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 179115935120030395086917371002292251361111321466979 + (53857541323601896596157282569294853195694972948 : Int) * 7) * (1253811545840212765608421597016045759527779250268853 : Int) = (179492937909295608363090471980277315333481186277615 : Int) * 7 * 179115935120030395086917371002292251361111321466979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH4)) = N3.frac (179492937909295608363090471980277315333481186277615) (1253811545840212765608421597016045759527779250268853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1253811545840212765608421597016045759527779250268853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1253811545840212765608421597016045759527779250268853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179492937909295608363090471980277315333481186277615 : Int) * 1253811545840212765608421597016045759527779250268853 = (179492937909295608363090471980277315333481186277615 : Int) * 1253811545840212765608421597016045759527779250268853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH4)) = q11EdgeS003G031082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 3 2 q11EdgeS003G031082P00LogH4 q11EdgeS003G031082P00LogH3 q11EdgeS003G031082P00LogH4_exact hBridge32
theorem q11EdgeS003G031082P00LogH2_exact : hsum (q11EdgeS003G031082P00LogY ^ 2) 2 4 = q11EdgeS003G031082P00LogH2 := by
  have hBridge1 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt2 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge6 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge8 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P00LogH2 = N3.frac (1689741862418590159659453765599714262496952386329761501206366302202159204192) (8432411350573597973562777839861394673622438537549422603986132045188277000585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P00LogH3 = N3.frac (179492937909295608363090471980277315333481186277615) (1253811545840212765608421597016045759527779250268853) := rfl
  have hInt19 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1253811545840212765608421597016045759527779250268853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1686482270114719594712555567972278934724487707509884520797226409037655400117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3632000614439501767681 : Int) * (179492937909295608363090471980277315333481186277615 : Int) * (1686482270114719594712555567972278934724487707509884520797226409037655400117 : Int) = (651918460774112989379639525487065554492935763975396081827978632900760815 : Int) * 1345084335608476603327489 * 1253811545840212765608421597016045759527779250268853 := rfl
  have hBridge23 : ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH3) = N3.frac (651918460774112989379639525487065554492935763975396081827978632900760815) (1686482270114719594712555567972278934724487707509884520797226409037655400117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1686482270114719594712555567972278934724487707509884520797226409037655400117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8432411350573597973562777839861394673622438537549422603986132045188277000585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1686482270114719594712555567972278934724487707509884520797226409037655400117 + (651918460774112989379639525487065554492935763975396081827978632900760815 : Int) * 5) * (8432411350573597973562777839861394673622438537549422603986132045188277000585 : Int) = (1689741862418590159659453765599714262496952386329761501206366302202159204192 : Int) * 5 * 1686482270114719594712555567972278934724487707509884520797226409037655400117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH3)) = N3.frac (1689741862418590159659453765599714262496952386329761501206366302202159204192) (8432411350573597973562777839861394673622438537549422603986132045188277000585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8432411350573597973562777839861394673622438537549422603986132045188277000585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8432411350573597973562777839861394673622438537549422603986132045188277000585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1689741862418590159659453765599714262496952386329761501206366302202159204192 : Int) * 8432411350573597973562777839861394673622438537549422603986132045188277000585 = (1689741862418590159659453765599714262496952386329761501206366302202159204192 : Int) * 8432411350573597973562777839861394673622438537549422603986132045188277000585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH3)) = q11EdgeS003G031082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 2 3 q11EdgeS003G031082P00LogH3 q11EdgeS003G031082P00LogH2 q11EdgeS003G031082P00LogH3_exact hBridge32
theorem q11EdgeS003G031082P00LogH1_exact : hsum (q11EdgeS003G031082P00LogY ^ 2) 1 5 = q11EdgeS003G031082P00LogH1 := by
  have hBridge1 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt2 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge6 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge8 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P00LogH1 = N3.frac (3786905283170436772615096239155309123142784039555874716494507024260760578068902741807363188025179107) (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P00LogH2 = N3.frac (1689741862418590159659453765599714262496952386329761501206366302202159204192) (8432411350573597973562777839861394673622438537549422603986132045188277000585) := rfl
  have hInt19 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8432411350573597973562777839861394673622438537549422603986132045188277000585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3632000614439501767681 : Int) * (1689741862418590159659453765599714262496952386329761501206366302202159204192 : Int) * (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 : Int) = (6137143482548467520355049584688976226577454487714376797522305549866489985539735787145368225318752 : Int) * 1345084335608476603327489 * 8432411350573597973562777839861394673622438537549422603986132045188277000585 := rfl
  have hBridge23 : ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH2) = N3.frac (6137143482548467520355049584688976226577454487714376797522305549866489985539735787145368225318752) (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 + (6137143482548467520355049584688976226577454487714376797522305549866489985539735787145368225318752 : Int) * 3) * (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 : Int) = (3786905283170436772615096239155309123142784039555874716494507024260760578068902741807363188025179107 : Int) * 3 * 11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH2)) = N3.frac (3786905283170436772615096239155309123142784039555874716494507024260760578068902741807363188025179107) (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3786905283170436772615096239155309123142784039555874716494507024260760578068902741807363188025179107 : Int) * 11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 = (3786905283170436772615096239155309123142784039555874716494507024260760578068902741807363188025179107 : Int) * 11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH2)) = q11EdgeS003G031082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 1 4 q11EdgeS003G031082P00LogH2 q11EdgeS003G031082P00LogH1 q11EdgeS003G031082P00LogH2_exact hBridge32
theorem q11EdgeS003G031082P00LogH0_exact : hsum (q11EdgeS003G031082P00LogY ^ 2) 0 6 = q11EdgeS003G031082P00LogH0 := by
  have hBridge1 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt2 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge6 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge8 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P00LogH0 = N3.frac (15270110046100637133846918527937133656607758211415017106999076857707627218469091392734792967021153315091440227306694727436652) (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P00LogH1 = N3.frac (3786905283170436772615096239155309123142784039555874716494507024260760578068902741807363188025179107) (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065) := rfl
  have hInt19 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3632000614439501767681 : Int) * (3786905283170436772615096239155309123142784039555874716494507024260760578068902741807363188025179107 : Int) * (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 : Int) = (13754042315299221790780132747846353026749086727253576949159566203809905880542525118897428725068851626002605487063129040867 : Int) * 1345084335608476603327489 * 11342304419063664915284223568711860440748619755204481019090954156132682264250089018060653459399581065 := rfl
  have hBridge23 : ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH1) = N3.frac (13754042315299221790780132747846353026749086727253576949159566203809905880542525118897428725068851626002605487063129040867) (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 + (13754042315299221790780132747846353026749086727253576949159566203809905880542525118897428725068851626002605487063129040867 : Int) * 1) * (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 : Int) = (15270110046100637133846918527937133656607758211415017106999076857707627218469091392734792967021153315091440227306694727436652 : Int) * 1 * 15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH1)) = N3.frac (15270110046100637133846918527937133656607758211415017106999076857707627218469091392734792967021153315091440227306694727436652) (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15270110046100637133846918527937133656607758211415017106999076857707627218469091392734792967021153315091440227306694727436652 : Int) * 15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 = (15270110046100637133846918527937133656607758211415017106999076857707627218469091392734792967021153315091440227306694727436652 : Int) * 15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P00LogY ^ 2) * q11EdgeS003G031082P00LogH1)) = q11EdgeS003G031082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 0 5 q11EdgeS003G031082P00LogH1 q11EdgeS003G031082P00LogH0 q11EdgeS003G031082P00LogH1_exact hBridge32
theorem q11EdgeS003G031082P00LogP0_exact : (q11EdgeS003G031082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P00LogP0 := by
  have hBridge1 : q11EdgeS003G031082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082P00LogP1_exact : (q11EdgeS003G031082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P00LogP1 := by
  have hBridge1 : q11EdgeS003G031082P00LogP1 = N3.frac (3632000614439501767681) (1345084335608476603327489) := rfl
  have hBridge2 : q11EdgeS003G031082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt4 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge8 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge10 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3632000614439501767681 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1 * 1345084335608476603327489 := rfl
  have hBridge15 : (q11EdgeS003G031082P00LogP0 * (q11EdgeS003G031082P00LogY ^ 2)) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3632000614439501767681 : Int) * 1345084335608476603327489 = (3632000614439501767681 : Int) * 1345084335608476603327489 := rfl
  have hBridge19 : (q11EdgeS003G031082P00LogP0 * (q11EdgeS003G031082P00LogY ^ 2)) = q11EdgeS003G031082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 0 q11EdgeS003G031082P00LogP0 q11EdgeS003G031082P00LogP1 q11EdgeS003G031082P00LogP0_exact hBridge19
theorem q11EdgeS003G031082P00LogP2_exact : (q11EdgeS003G031082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P00LogP2 := by
  have hBridge1 : q11EdgeS003G031082P00LogP2 = N3.frac (13191428463288918376336116516062723696117761) (1809251869899296920069872434366588397586983045121) := rfl
  have hBridge2 : q11EdgeS003G031082P00LogP1 = N3.frac (3632000614439501767681) (1345084335608476603327489) := rfl
  have hBridge3 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt4 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge8 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge10 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge9.trans hBridge8
  have hInt11 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1809251869899296920069872434366588397586983045121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3632000614439501767681 : Int) * (3632000614439501767681 : Int) * (1809251869899296920069872434366588397586983045121 : Int) = (13191428463288918376336116516062723696117761 : Int) * 1345084335608476603327489 * 1345084335608476603327489 := rfl
  have hBridge15 : (q11EdgeS003G031082P00LogP1 * (q11EdgeS003G031082P00LogY ^ 2)) = N3.frac (13191428463288918376336116516062723696117761) (1809251869899296920069872434366588397586983045121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1809251869899296920069872434366588397586983045121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1809251869899296920069872434366588397586983045121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13191428463288918376336116516062723696117761 : Int) * 1809251869899296920069872434366588397586983045121 = (13191428463288918376336116516062723696117761 : Int) * 1809251869899296920069872434366588397586983045121 := rfl
  have hBridge19 : (q11EdgeS003G031082P00LogP1 * (q11EdgeS003G031082P00LogY ^ 2)) = q11EdgeS003G031082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 1 q11EdgeS003G031082P00LogP1 q11EdgeS003G031082P00LogP2 q11EdgeS003G031082P00LogP1_exact hBridge19
theorem q11EdgeS003G031082P00LogP3_exact : (q11EdgeS003G031082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P00LogP3 := by
  have hBridge1 : q11EdgeS003G031082P00LogP3 = N3.frac (47911276284000084130101595298133600935824403663020495836639882241) (2433596349371889747059964744548743051550487312424075787586185294426631169) := rfl
  have hBridge2 : q11EdgeS003G031082P00LogP2 = N3.frac (13191428463288918376336116516062723696117761) (1809251869899296920069872434366588397586983045121) := rfl
  have hBridge3 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt4 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge8 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge10 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge9.trans hBridge8
  have hInt11 : (1809251869899296920069872434366588397586983045121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2433596349371889747059964744548743051550487312424075787586185294426631169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13191428463288918376336116516062723696117761 : Int) * (3632000614439501767681 : Int) * (2433596349371889747059964744548743051550487312424075787586185294426631169 : Int) = (47911276284000084130101595298133600935824403663020495836639882241 : Int) * 1809251869899296920069872434366588397586983045121 * 1345084335608476603327489 := rfl
  have hBridge15 : (q11EdgeS003G031082P00LogP2 * (q11EdgeS003G031082P00LogY ^ 2)) = N3.frac (47911276284000084130101595298133600935824403663020495836639882241) (2433596349371889747059964744548743051550487312424075787586185294426631169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2433596349371889747059964744548743051550487312424075787586185294426631169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2433596349371889747059964744548743051550487312424075787586185294426631169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47911276284000084130101595298133600935824403663020495836639882241 : Int) * 2433596349371889747059964744548743051550487312424075787586185294426631169 = (47911276284000084130101595298133600935824403663020495836639882241 : Int) * 2433596349371889747059964744548743051550487312424075787586185294426631169 := rfl
  have hBridge19 : (q11EdgeS003G031082P00LogP2 * (q11EdgeS003G031082P00LogY ^ 2)) = q11EdgeS003G031082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 2 q11EdgeS003G031082P00LogP2 q11EdgeS003G031082P00LogP3 q11EdgeS003G031082P00LogP2_exact hBridge19
theorem q11EdgeS003G031082P00LogP4_exact : (q11EdgeS003G031082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P00LogP4 := by
  have hBridge1 : q11EdgeS003G031082P00LogP4 = N3.frac (174013784902069034555251459957933117968593004511670951222175695368136025226343179653121) (3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641) := rfl
  have hBridge2 : q11EdgeS003G031082P00LogP3 = N3.frac (47911276284000084130101595298133600935824403663020495836639882241) (2433596349371889747059964744548743051550487312424075787586185294426631169) := rfl
  have hBridge3 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt4 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge8 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge10 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge9.trans hBridge8
  have hInt11 : (2433596349371889747059964744548743051550487312424075787586185294426631169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47911276284000084130101595298133600935824403663020495836639882241 : Int) * (3632000614439501767681 : Int) * (3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641 : Int) = (174013784902069034555251459957933117968593004511670951222175695368136025226343179653121 : Int) * 2433596349371889747059964744548743051550487312424075787586185294426631169 * 1345084335608476603327489 := rfl
  have hBridge15 : (q11EdgeS003G031082P00LogP3 * (q11EdgeS003G031082P00LogY ^ 2)) = N3.frac (174013784902069034555251459957933117968593004511670951222175695368136025226343179653121) (3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174013784902069034555251459957933117968593004511670951222175695368136025226343179653121 : Int) * 3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641 = (174013784902069034555251459957933117968593004511670951222175695368136025226343179653121 : Int) * 3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641 := rfl
  have hBridge19 : (q11EdgeS003G031082P00LogP3 * (q11EdgeS003G031082P00LogY ^ 2)) = q11EdgeS003G031082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 3 q11EdgeS003G031082P00LogP3 q11EdgeS003G031082P00LogP4 q11EdgeS003G031082P00LogP3_exact hBridge19
theorem q11EdgeS003G031082P00LogP5_exact : (q11EdgeS003G031082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P00LogP5 := by
  have hBridge1 : q11EdgeS003G031082P00LogP5 = N3.frac (632018173685258029440381169652935586945831820348862194328236367250111945138649064603882814601378831908582401) (4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449) := rfl
  have hBridge2 : q11EdgeS003G031082P00LogP4 = N3.frac (174013784902069034555251459957933117968593004511670951222175695368136025226343179653121) (3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641) := rfl
  have hBridge3 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt4 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge8 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge10 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge9.trans hBridge8
  have hInt11 : (3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174013784902069034555251459957933117968593004511670951222175695368136025226343179653121 : Int) * (3632000614439501767681 : Int) * (4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449 : Int) = (632018173685258029440381169652935586945831820348862194328236367250111945138649064603882814601378831908582401 : Int) * 3273392328734102428653455575385818309018360679712692934802584172044064145526721217333521921904641 * 1345084335608476603327489 := rfl
  have hBridge15 : (q11EdgeS003G031082P00LogP4 * (q11EdgeS003G031082P00LogY ^ 2)) = N3.frac (632018173685258029440381169652935586945831820348862194328236367250111945138649064603882814601378831908582401) (4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (632018173685258029440381169652935586945831820348862194328236367250111945138649064603882814601378831908582401 : Int) * 4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449 = (632018173685258029440381169652935586945831820348862194328236367250111945138649064603882814601378831908582401 : Int) * 4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449 := rfl
  have hBridge19 : (q11EdgeS003G031082P00LogP4 * (q11EdgeS003G031082P00LogY ^ 2)) = q11EdgeS003G031082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 4 q11EdgeS003G031082P00LogP4 q11EdgeS003G031082P00LogP5 q11EdgeS003G031082P00LogP4_exact hBridge19
theorem q11EdgeS003G031082P00LogP6_exact : (q11EdgeS003G031082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P00LogP6 := by
  have hBridge1 : q11EdgeS003G031082P00LogP6 = N3.frac (2295490395161788910217082666643146481954603099981329537039804763893868492049921814705397607941979747812057666305351146234347182081) (5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561) := rfl
  have hBridge2 : q11EdgeS003G031082P00LogP5 = N3.frac (632018173685258029440381169652935586945831820348862194328236367250111945138649064603882814601378831908582401) (4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449) := rfl
  have hBridge3 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hInt4 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge8 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge10 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge9.trans hBridge8
  have hInt11 : (4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (632018173685258029440381169652935586945831820348862194328236367250111945138649064603882814601378831908582401 : Int) * (3632000614439501767681 : Int) * (5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561 : Int) = (2295490395161788910217082666643146481954603099981329537039804763893868492049921814705397607941979747812057666305351146234347182081 : Int) * 4402988745681194202613604154455782771596250829635718190490596620924622601035656238850186302538552514708640006297151976449 * 1345084335608476603327489 := rfl
  have hBridge15 : (q11EdgeS003G031082P00LogP5 * (q11EdgeS003G031082P00LogY ^ 2)) = N3.frac (2295490395161788910217082666643146481954603099981329537039804763893868492049921814705397607941979747812057666305351146234347182081) (5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2295490395161788910217082666643146481954603099981329537039804763893868492049921814705397607941979747812057666305351146234347182081 : Int) * 5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561 = (2295490395161788910217082666643146481954603099981329537039804763893868492049921814705397607941979747812057666305351146234347182081 : Int) * 5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561 := rfl
  have hBridge19 : (q11EdgeS003G031082P00LogP5 * (q11EdgeS003G031082P00LogY ^ 2)) = q11EdgeS003G031082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00LogY ^ 2) 5 q11EdgeS003G031082P00LogP5 q11EdgeS003G031082P00LogP6 q11EdgeS003G031082P00LogP5_exact hBridge19
def q11EdgeS003G031082P00LogPositive : QI := ⟨((1638618679583 : Rat) / 1099511627776), ((1638618679585 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082P00LogPositive_exact : logPos q11EdgeS003G031082P00LogArgument q11EdgeS003G031082P00LogK = q11EdgeS003G031082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082P00LogArgument q11EdgeS003G031082P00LogK q11EdgeS003G031082P00LogDown q11EdgeS003G031082P00LogUp q11EdgeS003G031082P00LogY q11EdgeS003G031082P00LogH0 q11EdgeS003G031082P00LogP6 q11EdgeS003G031082P00LogPositive
    q11EdgeS003G031082P00LogDown_exact q11EdgeS003G031082P00LogUp_exact q11EdgeS003G031082P00LogY_exact q11EdgeS003G031082P00LogH0_exact q11EdgeS003G031082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P00LogDown = N3.frac (610021895679) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G031082P00LogUp = N3.frac (1220043791359) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P00LogY = N3.frac (60266081791) (1159777709567) := rfl
  have hBridge7 : q11EdgeS003G031082P00LogH0 = N3.frac (15270110046100637133846918527937133656607758211415017106999076857707627218469091392734792967021153315091440227306694727436652) (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785) := rfl
  have hBridge8 : q11EdgeS003G031082P00LogP6 = N3.frac (2295490395161788910217082666643146481954603099981329537039804763893868492049921814705397607941979747812057666305351146234347182081) (5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (610021895679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610021895678 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1159777709567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159777709566 rfl
  have hInt15 : (0 : Int) * 1159777709567 ≤ (60266081791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60266081791 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G031082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60266081791 : Int) * (15270110046100637133846918527937133656607758211415017106999076857707627218469091392734792967021153315091440227306694727436652 : Int) * (17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095 : Int) = (920269700995871778125630206477972615455222063974289290816070564468103130712796087680009136121948391314451531382852896085565721203203732 : Int) * 1159777709567 * 15256356003785337912056138395189287303581009124687763530049917291503817312588548867615895538296084463465437621819631598395785 := rfl
  have hBridge21 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0) = N3.frac (920269700995871778125630206477972615455222063974289290816070564468103130712796087680009136121948391314451531382852896085565721203203732) (17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (920269700995871778125630206477972615455222063974289290816070564468103130712796087680009136121948391314451531382852896085565721203203732 : Int) * (17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095 : Int) = (1840539401991743556251260412955945230910444127948578581632141128936206261425592175360018272243896782628903062765705792171131442406407464 : Int) * 1 * 17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0)) = N3.frac (1840539401991743556251260412955945230910444127948578581632141128936206261425592175360018272243896782628903062765705792171131442406407464) (17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6868657291441985994469937456689419697635348121850430089932991582373414998934580266189114226905471009738772998588233167910455967288839855630836762719676569087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60266081791 : Int) * (2295490395161788910217082666643146481954603099981329537039804763893868492049921814705397607941979747812057666305351146234347182081 : Int) * (6868657291441985994469937456689419697635348121850430089932991582373414998934580266189114226905471009738772998588233167910455967288839855630836762719676569087 : Int) = (138340211905275281141019459553324253291070015972416956452165037923499322185278421340190638809407102664107020613566876959934768928783915587071 : Int) * 1159777709567 * 5922391191676188862489629356773402041946668561179139730943405599571239926269084059447588128458061734400046134343669308906846276641671526362306561 := rfl
  have hBridge31 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) = N3.frac (138340211905275281141019459553324253291070015972416956452165037923499322185278421340190638809407102664107020613566876959934768928783915587071) (6868657291441985994469937456689419697635348121850430089932991582373414998934580266189114226905471009738772998588233167910455967288839855630836762719676569087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1159777709567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60266081791 : Int) * (60266081791 : Int) * (1345084335608476603327489 : Int) = (3632000614439501767681 : Int) * 1159777709567 * 1159777709567 := rfl
  have hBridge36 : (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) = N3.frac (3632000614439501767681) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G031082P00LogY ^ 2) = (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogY) := pow_two q11EdgeS003G031082P00LogY
  have hBridge38 : (q11EdgeS003G031082P00LogY ^ 2) = N3.frac (3632000614439501767681) (1345084335608476603327489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1345084335608476603327489 - (3632000614439501767681 : Int) * 1) * (1345084335608476603327489 : Int) = (1341452334994037101559808 : Int) * 1 * 1345084335608476603327489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2)) = N3.frac (1341452334994037101559808) (1345084335608476603327489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6868657291441985994469937456689419697635348121850430089932991582373414998934580266189114226905471009738772998588233167910455967288839855630836762719676569087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1345084335608476603327489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6850110523152095544941549013065471265223053143003164165456298846106950400432241819981238731227271714985918578112524644002890606628857665954287926027499864064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1341452334994037101559808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (138340211905275281141019459553324253291070015972416956452165037923499322185278421340190638809407102664107020613566876959934768928783915587071 : Int) * 1345084335608476603327489 * (6850110523152095544941549013065471265223053143003164165456298846106950400432241819981238731227271714985918578112524644002890606628857665954287926027499864064 : Int) = (138340211905275281141019459553324253291070015972416956452165037923499322185278421340190638809407102664107020613566876959934768928783915587071 : Int) * 6868657291441985994469937456689419697635348121850430089932991582373414998934580266189114226905471009738772998588233167910455967288839855630836762719676569087 * (1341452334994037101559808 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2))) = N3.frac (138340211905275281141019459553324253291070015972416956452165037923499322185278421340190638809407102664107020613566876959934768928783915587071) (6850110523152095544941549013065471265223053143003164165456298846106950400432241819981238731227271714985918578112524644002890606628857665954287926027499864064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6850110523152095544941549013065471265223053143003164165456298846106950400432241819981238731227271714985918578112524644002890606628857665954287926027499864064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3425055261576047772470774506532735632611526571501582082728149423053475200216120909990619365613635857492959289056262322001445303314428832977143963013749932032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (138340211905275281141019459553324253291070015972416956452165037923499322185278421340190638809407102664107020613566876959934768928783915587071 : Int) * (3425055261576047772470774506532735632611526571501582082728149423053475200216120909990619365613635857492959289056262322001445303314428832977143963013749932032 : Int) = (138340211905275281141019459553324253291070015972416956452165037923499322185278421340190638809407102664107020613566876959934768928783915587071 : Int) * 1 * 6850110523152095544941549013065471265223053143003164165456298846106950400432241819981238731227271714985918578112524644002890606628857665954287926027499864064 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2)))) = N3.frac (138340211905275281141019459553324253291070015972416956452165037923499322185278421340190638809407102664107020613566876959934768928783915587071) (3425055261576047772470774506532735632611526571501582082728149423053475200216120909990619365613635857492959289056262322001445303314428832977143963013749932032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G031082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G031082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G031082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G031082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1220043791359 : Int) * 549755813888 - (610021895679 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G031082P00LogUp - q11EdgeS003G031082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1220043791358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (610021895679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1220043791358 : Int) = (1 : Int) * 1099511627776 * (610021895679 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G031082P00LogUp - q11EdgeS003G031082P00LogDown) / q11EdgeS003G031082P00LogDown) = N3.frac (1) (1220043791358) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3425055261576047772470774506532735632611526571501582082728149423053475200216120909990619365613635857492959289056262322001445303314428832977143963013749932032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20930893265186958609543621984366717754848217936954112727783135363104570667987405561053785012083330240234751210899380856675499075810398423749213107306249584640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1840539401991743556251260412955945230910444127948578581632141128936206261425592175360018272243896782628903062765705792171131442406407464 : Int) * 3425055261576047772470774506532735632611526571501582082728149423053475200216120909990619365613635857492959289056262322001445303314428832977143963013749932032 - (138340211905275281141019459553324253291070015972416956452165037923499322185278421340190638809407102664107020613566876959934768928783915587071 : Int) * 17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095) * (20930893265186958609543621984366717754848217936954112727783135363104570667987405561053785012083330240234751210899380856675499075810398423749213107306249584640 : Int) = (2177245042725178250465202945313479336106548274410207515512898231670461999865962370609871768610279513177953044013718163329095716444311075655399285165284828223 : Int) * 17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095 * 3425055261576047772470774506532735632611526571501582082728149423053475200216120909990619365613635857492959289056262322001445303314428832977143963013749932032 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2))))) = N3.frac (2177245042725178250465202945313479336106548274410207515512898231670461999865962370609871768610279513177953044013718163329095716444311075655399285165284828223) (20930893265186958609543621984366717754848217936954112727783135363104570667987405561053785012083330240234751210899380856675499075810398423749213107306249584640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G031082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (20930893265186958609543621984366717754848217936954112727783135363104570667987405561053785012083330240234751210899380856675499075810398423749213107306249584640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1996125532644935475305902670323058867916890901275073311594308410940606180952778392892244816978772186301684495058000646274137408810653536200448332529664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2177245042725178250465202945313479336106548274410207515512898231670461999865962370609871768610279513177953044013718163329095716444311075655399285165284828223 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 20930893265186958609543621984366717754848217936954112727783135363104570667987405561053785012083330240234751210899380856675499075810398423749213107306249584640) * (1996125532644935475305902670323058867916890901275073311594308410940606180952778392892244816978772186301684495058000646274137408810653536200448332529664000000000000000000000 : Int) = (2974855837770095284264335081306573804259749038365451379585315150111897626290731638694540973148402055890353068733099154609341326591039329508488239391958031589843227815451151 : Int) * 20930893265186958609543621984366717754848217936954112727783135363104570667987405561053785012083330240234751210899380856675499075810398423749213107306249584640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2))))) + ((q11EdgeS003G031082P00LogK : Rat) * L2.lo)) = N3.frac (2974855837770095284264335081306573804259749038365451379585315150111897626290731638694540973148402055890353068733099154609341326591039329508488239391958031589843227815451151) (1996125532644935475305902670323058867916890901275073311594308410940606180952778392892244816978772186301684495058000646274137408810653536200448332529664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3425055261576047772470774506532735632611526571501582082728149423053475200216120909990619365613635857492959289056262322001445303314428832977143963013749932032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (188378039386682627485892597859300459793633961432587014550048218267941136011886650049484065108749972162112760898094427710079491682293585813742917965756246261760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1840539401991743556251260412955945230910444127948578581632141128936206261425592175360018272243896782628903062765705792171131442406407464 : Int) * 3425055261576047772470774506532735632611526571501582082728149423053475200216120909990619365613635857492959289056262322001445303314428832977143963013749932032 + (138340211905275281141019459553324253291070015972416956452165037923499322185278421340190638809407102664107020613566876959934768928783915587071 : Int) * 17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095) * (188378039386682627485892597859300459793633961432587014550048218267941136011886650049484065108749972162112760898094427710079491682293585813742917965756246261760 : Int) = (19595205384526619471610136088102239537099485335359729657317841050899367736947832920414286298118863039571846430904756521734128940355265273723175732718278031817 : Int) * 17693981622408908385581598263495398720362296159668901900913007653518085511831148481555814827326567372922319336501283877983202718846975095 * 3425055261576047772470774506532735632611526571501582082728149423053475200216120909990619365613635857492959289056262322001445303314428832977143963013749932032 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2))))) = N3.frac (19595205384526619471610136088102239537099485335359729657317841050899367736947832920414286298118863039571846430904756521734128940355265273723175732718278031817) (188378039386682627485892597859300459793633961432587014550048218267941136011886650049484065108749972162112760898094427710079491682293585813742917965756246261760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (188378039386682627485892597859300459793633961432587014550048218267941136011886650049484065108749972162112760898094427710079491682293585813742917965756246261760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1220043791358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (62792679795560875828630865953100153264544653810862338183349406089313712003962216683161355036249990720704253632698142570026497227431195271247639321918748753920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((19595205384526619471610136088102239537099485335359729657317841050899367736947832920414286298118863039571846430904756521734128940355265273723175732718278031817 : Int) * 1220043791358 + (1 : Int) * 188378039386682627485892597859300459793633961432587014550048218267941136011886650049484065108749972162112760898094427710079491682293585813742917965756246261760) * (62792679795560875828630865953100153264544653810862338183349406089313712003962216683161355036249990720704253632698142570026497227431195271247639321918748753920 : Int) = (6531735128227007386133255543275651484205562627147718604521223598792591684024123186207324607768232083756202435853258394439624479931636511847897801013386810179 : Int) * 188378039386682627485892597859300459793633961432587014550048218267941136011886650049484065108749972162112760898094427710079491682293585813742917965756246261760 * 1220043791358 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2))))) + ((q11EdgeS003G031082P00LogUp - q11EdgeS003G031082P00LogDown) / q11EdgeS003G031082P00LogDown)) = N3.frac (6531735128227007386133255543275651484205562627147718604521223598792591684024123186207324607768232083756202435853258394439624479931636511847897801013386810179) (62792679795560875828630865953100153264544653810862338183349406089313712003962216683161355036249990720704253632698142570026497227431195271247639321918748753920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G031082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (62792679795560875828630865953100153264544653810862338183349406089313712003962216683161355036249990720704253632698142570026497227431195271247639321918748753920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5988376597934806425917708010969176603750672703825219934782925232821818542858335178676734450936316558905053485174001938822412226431960608601344997588992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6531735128227007386133255543275651484205562627147718604521223598792591684024123186207324607768232083756202435853258394439624479931636511847897801013386810179 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 62792679795560875828630865953100153264544653810862338183349406089313712003962216683161355036249990720704253632698142570026497227431195271247639321918748753920) * (5988376597934806425917708010969176603750672703825219934782925232821818542858335178676734450936316558905053485174001938822412226431960608601344997588992000000000000000000000 : Int) = (8924567513315194665779687379208564112549524094144443773127857282325260669932922501547751101469715404730525188053221632023152023697840619028332697222924066927245984281375187 : Int) * 62792679795560875828630865953100153264544653810862338183349406089313712003962216683161355036249990720704253632698142570026497227431195271247639321918748753920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2))))) + ((q11EdgeS003G031082P00LogUp - q11EdgeS003G031082P00LogDown) / q11EdgeS003G031082P00LogDown)) + ((q11EdgeS003G031082P00LogK : Rat) * L2.hi)) = N3.frac (8924567513315194665779687379208564112549524094144443773127857282325260669932922501547751101469715404730525188053221632023152023697840619028332697222924066927245984281375187) (5988376597934806425917708010969176603750672703825219934782925232821818542858335178676734450936316558905053485174001938822412226431960608601344997588992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1996125532644935475305902670323058867916890901275073311594308410940606180952778392892244816978772186301684495058000646274137408810653536200448332529664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1638618679583 : Int) * 1996125532644935475305902670323058867916890901275073311594308410940606180952778392892244816978772186301684495058000646274137408810653536200448332529664000000000000000000000 ≤ (2974855837770095284264335081306573804259749038365451379585315150111897626290731638694540973148402055890353068733099154609341326591039329508488239391958031589843227815451151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 976917938107767259007790227562897460420679812645943651919296356742782046715658632995472827074704197481553576038685907682718291445196640432009938575244604016695559822770176 rfl
  have hInt114 : (2974855837770095284264335081306573804259749038365451379585315150111897626290731638694540973148402055890353068733099154609341326591039329508488239391958031589843227815451151 : Int) * 1099511627776 < ((1638618679583 : Int)+1) * 1996125532644935475305902670323058867916890901275073311594308410940606180952778392892244816978772186301684495058000646274137408810653536200448332529664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019207594537168216298112442760161407496211088629129659675012054197824134237119759896771989904067988820130919019314738591419117365456895768438393954419395983304440177229823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2))))) + ((q11EdgeS003G031082P00LogK : Rat) * L2.lo))) = N3.frac (1638618679583) 1099511627776 := root129_rdn_cert (1638618679583 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5988376597934806425917708010969176603750672703825219934782925232821818542858335178676734450936316558905053485174001938822412226431960608601344997588992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1638618679585 : Int)-1) * 5988376597934806425917708010969176603750672703825219934782925232821818542858335178676734450936316558905053485174001938822412226431960608601344997588992000000000000000000000 < (8924567513315194665779687379208564112549524094144443773127857282325260669932922501547751101469715404730525188053221632023152023697840619028332697222924066927245984281375187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2339674173823338132040551427351218273056247605526068784978874437287776757858374594793458397089101451045847668434099352644349721416590391144060996082870741974141458146394111 rfl
  have hInt118 : (8924567513315194665779687379208564112549524094144443773127857282325260669932922501547751101469715404730525188053221632023152023697840619028332697222924066927245984281375187 : Int) * 1099511627776 ≤ (1638618679585 : Int) * 5988376597934806425917708010969176603750672703825219934782925232821818542858335178676734450936316558905053485174001938822412226431960608601344997588992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3648702424111468293877156583617958330694425098299151149804050795534041784999960583883276053847215107859205816739902586178062505015370217457284001506121258025858541853605888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2))))) + ((q11EdgeS003G031082P00LogUp - q11EdgeS003G031082P00LogDown) / q11EdgeS003G031082P00LogDown)) + ((q11EdgeS003G031082P00LogK : Rat) * L2.hi))) = N3.frac (1638618679585) 1099511627776 := root129_rup_cert (1638618679585 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G031082P00LogPositive.lo = N3.frac (1638618679583) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G031082P00LogPositive.hi = N3.frac (1638618679585) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1638618679583 : Int) * 1099511627776 = (1638618679583 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2))))) + ((q11EdgeS003G031082P00LogK : Rat) * L2.lo))) = q11EdgeS003G031082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1638618679585 : Int) * 1099511627776 = (1638618679585 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P00LogY * q11EdgeS003G031082P00LogP6) / ((1 : Rat) - (q11EdgeS003G031082P00LogY ^ 2))))) + ((q11EdgeS003G031082P00LogUp - q11EdgeS003G031082P00LogDown) / q11EdgeS003G031082P00LogDown)) + ((q11EdgeS003G031082P00LogK : Rat) * L2.hi))) = q11EdgeS003G031082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G031082P00LogValue : QI := ⟨((1638618679583 : Rat) / 1099511627776), ((1638618679585 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082P00LogValue_exact : logI q11EdgeS003G031082P00LogArgument = q11EdgeS003G031082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082P00LogArgument q11EdgeS003G031082P00LogK q11EdgeS003G031082P00LogPositive q11EdgeS003G031082P00LogValue q11EdgeS003G031082P00LogK_exact q11EdgeS003G031082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P00LogArgument = N3.frac (7476670230783685553012961174760252548993841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (7476670230783685553012961174760252548993841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7476670230783685553012961174760252548993840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P00LogPositive.lo = N3.frac (1638618679583) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G031082P00LogPositive.hi = N3.frac (1638618679585) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G031082P00LogValue.lo = N3.frac (1638618679583) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G031082P00LogValue.hi = N3.frac (1638618679585) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1638618679583 : Int) * 1099511627776 = (1638618679583 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G031082P00LogPositive.lo = q11EdgeS003G031082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1638618679585 : Int) * 1099511627776 = (1638618679585 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G031082P00LogPositive.hi = q11EdgeS003G031082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082P00AtanMagnitude : Rat := ((2676336294126444366471 : Rat) / 560262680825000000000)
def q11EdgeS003G031082P00AtanReduced : Rat := ((560262680825000000000 : Rat) / 2676336294126444366471)
def q11EdgeS003G031082P00AtanRatio : Rat := ((-435285570826444366471 : Rat) / 11265607857330777465884)
def q11EdgeS003G031082P00AtanDown : Rat := ((-21241709839 : Rat) / 549755813888)
def q11EdgeS003G031082P00AtanUp : Rat := ((-42483419677 : Rat) / 1099511627776)
def q11EdgeS003G031082P00AtanIndex : Nat := 1
theorem q11EdgeS003G031082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082P00AtanArgument = q11EdgeS003G031082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082P00AtanArgument = N3.frac (2676336294126444366471) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (2676336294126444366471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2676336294126444366471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082P00AtanMagnitude = N3.frac (2676336294126444366471) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2676336294126444366471 : Int) * 560262680825000000000 = (2676336294126444366471 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082P00AtanArgument = q11EdgeS003G031082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082P00AtanMagnitude = q11EdgeS003G031082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G031082P00AtanMagnitude = N3.frac (2676336294126444366471) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (1 : Int) * 560262680825000000000 < (2676336294126444366471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2116073613301444366470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2676336294126444366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2676336294126444366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 560262680825000000000 * (2676336294126444366471 : Int) = (560262680825000000000 : Int) * 1 * (2676336294126444366471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082P00AtanMagnitude) = N3.frac (560262680825000000000) (2676336294126444366471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082P00AtanReduced = N3.frac (560262680825000000000) (2676336294126444366471) := rfl
  have hInt14 : (2676336294126444366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2676336294126444366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560262680825000000000 : Int) * 2676336294126444366471 = (560262680825000000000 : Int) * 2676336294126444366471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082P00AtanMagnitude) = q11EdgeS003G031082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082P00AtanIndex_exact : atIdx q11EdgeS003G031082P00AtanReduced = q11EdgeS003G031082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G031082P00AtanReduced = N3.frac (560262680825000000000) (2676336294126444366471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2676336294126444366471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2676336294126444366470 rfl
  have hInt12 : (1 : Int) * 2676336294126444366471 ≤ (560262680825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1805765152473555633529 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2676336294126444366471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2676336294126444366470 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (560262680825000000000 : Int) * 8 < (3 : Int) * 2676336294126444366471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3546907435779333099412 rfl
  have hBridge25 : q11EdgeS003G031082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G031082P00AtanIndex]
theorem q11EdgeS003G031082P00AtanRatio_exact : (q11EdgeS003G031082P00AtanReduced - (q11EdgeS003G031082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082P00AtanReduced * ((q11EdgeS003G031082P00AtanIndex : Rat) / 4)) = q11EdgeS003G031082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G031082P00AtanReduced = N3.frac (560262680825000000000) (2676336294126444366471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G031082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G031082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2676336294126444366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10705345176505777465884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((560262680825000000000 : Int) * 4 - (1 : Int) * 2676336294126444366471) * (10705345176505777465884 : Int) = (-435285570826444366471 : Int) * 2676336294126444366471 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082P00AtanReduced - ((q11EdgeS003G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-435285570826444366471) (10705345176505777465884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2676336294126444366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2676336294126444366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560262680825000000000 : Int) * (1 : Int) * (2676336294126444366471 : Int) = (140065670206250000000 : Int) * 2676336294126444366471 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082P00AtanReduced * ((q11EdgeS003G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (140065670206250000000) (2676336294126444366471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2676336294126444366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2676336294126444366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2676336294126444366471 + (140065670206250000000 : Int) * 1) * (2676336294126444366471 : Int) = (2816401964332694366471 : Int) * 1 * 2676336294126444366471 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082P00AtanReduced * ((q11EdgeS003G031082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2816401964332694366471) (2676336294126444366471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10705345176505777465884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2676336294126444366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11265607857330777465884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2816401964332694366471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-435285570826444366471 : Int) * 2676336294126444366471 * (11265607857330777465884 : Int) = (-435285570826444366471 : Int) * 10705345176505777465884 * (2816401964332694366471 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P00AtanReduced - ((q11EdgeS003G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P00AtanReduced * ((q11EdgeS003G031082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-435285570826444366471) (11265607857330777465884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082P00AtanRatio = N3.frac (-435285570826444366471) (11265607857330777465884) := rfl
  have hInt35 : (11265607857330777465884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11265607857330777465884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-435285570826444366471 : Int) * 11265607857330777465884 = (-435285570826444366471 : Int) * 11265607857330777465884 := rfl
  have hBridge38 : ((q11EdgeS003G031082P00AtanReduced - ((q11EdgeS003G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P00AtanReduced * ((q11EdgeS003G031082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082P00AtanDown_exact : rdn q11EdgeS003G031082P00AtanRatio = q11EdgeS003G031082P00AtanDown := by
  have hBridge1 : q11EdgeS003G031082P00AtanRatio = N3.frac (-435285570826444366471) (11265607857330777465884) := rfl
  have hInt2 : 0 < (11265607857330777465884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-42483419678 : Int) * 11265607857330777465884 ≤ (-435285570826444366471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3968584984341012566856 rfl
  have hInt4 : (-435285570826444366471 : Int) * 1099511627776 < ((-42483419678 : Int)+1) * 11265607857330777465884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7297022872989764899027 rfl
  have hBridge5 : (rdn q11EdgeS003G031082P00AtanRatio) = N3.frac (-42483419678) 1099511627776 := root129_rdn_cert (-42483419678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-42483419678 : Int) * 549755813888 = (-21241709839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082P00AtanRatio) = q11EdgeS003G031082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082P00AtanUp_exact : rup q11EdgeS003G031082P00AtanRatio = q11EdgeS003G031082P00AtanUp := by
  have hBridge1 : q11EdgeS003G031082P00AtanRatio = N3.frac (-435285570826444366471) (11265607857330777465884) := rfl
  have hInt2 : 0 < (11265607857330777465884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-42483419677 : Int)-1) * 11265607857330777465884 < (-435285570826444366471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3968584984341012566855 rfl
  have hInt4 : (-435285570826444366471 : Int) * 1099511627776 ≤ (-42483419677 : Int) * 11265607857330777465884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7297022872989764899028 rfl
  have hBridge5 : (rup q11EdgeS003G031082P00AtanRatio) = N3.frac (-42483419677) 1099511627776 := root129_rup_cert (-42483419677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P00AtanUp = N3.frac (-42483419677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-42483419677 : Int) * 1099511627776 = (-42483419677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082P00AtanRatio) = q11EdgeS003G031082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082P00AtanH0 : Rat := ((1247634926317951652394782855759808532152842683883318169799602732535408562995456229304837305779723963232791544210884615411 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G031082P00AtanH1 : Rat := ((1375478508889934594267336683141712261658096975344446578982223599982273137082582168431740200668589 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G031082P00AtanH2 : Rat := ((2730180424254088186326838145584749510853020789227353903529853690009719731 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G031082P00AtanH3 : Rat := ((9032553722867873905647287879370117801605527567999 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G031082P00AtanH4 : Rat := ((3320485111808271805788695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G031082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P00AtanP1 : Rat := ((451210236884269405921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G031082P00AtanP2 : Rat := ((203590677869158511448320796959878269858241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G031082P00AtanP3 : Rat := ((91862197988771996842420007686562065094749428714900089956044961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G031082P00AtanP4 : Rat := ((41449164115223469287588281155543111469009742967544254211567117505722132666235614081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G031082P00AtanP5 : Rat := ((18702287159084940498082148990119238510359819385490110299316458275536072073958790231966247354818492373601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G031082P00AtanP6 : Rat := ((8438663419328345901713591145435599003747491686353150135776808898986112158690021775485363026058679013225793327825025453491521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G031082P00AtanH6_exact : hsum (-q11EdgeS003G031082P00AtanDown ^ 2) 6 0 = q11EdgeS003G031082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge8 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (-451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082P00AtanH5_exact : hsum (-q11EdgeS003G031082P00AtanDown ^ 2) 5 1 = q11EdgeS003G031082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge8 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (-451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-451210236884269405921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH6)) = q11EdgeS003G031082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P00AtanDown ^ 2) 5 0 q11EdgeS003G031082P00AtanH6 q11EdgeS003G031082P00AtanH5 q11EdgeS003G031082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e8f15944a3a9c5b : q11EdgeS003G031082P00AtanH4 = N3.frac (3320485111808271805788695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanH4_exact : hsum (-q11EdgeS003G031082P00AtanDown ^ 2) 4 2 = q11EdgeS003G031082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge8 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (-451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P00AtanH4 = N3.frac (3320485111808271805788695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e8f15944a3a9c5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-451210236884269405921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-451210236884269405921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH5) = N3.frac (-451210236884269405921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-451210236884269405921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320485111808271805788695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH5)) = N3.frac (3320485111808271805788695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320485111808271805788695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320485111808271805788695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH5)) = q11EdgeS003G031082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P00AtanDown ^ 2) 4 1 q11EdgeS003G031082P00AtanH5 q11EdgeS003G031082P00AtanH4 q11EdgeS003G031082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a5887149892d23dc : q11EdgeS003G031082P00AtanH3 = N3.frac (9032553722867873905647287879370117801605527567999) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanH3_exact : hsum (-q11EdgeS003G031082P00AtanDown ^ 2) 3 3 = q11EdgeS003G031082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge8 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (-451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P00AtanH3 = N3.frac (9032553722867873905647287879370117801605527567999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5887149892d23dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P00AtanH4 = N3.frac (3320485111808271805788695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e8f15944a3a9c5b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-451210236884269405921 : Int) * (3320485111808271805788695 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1498236873869700105430289008840483216507863095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH4) = N3.frac (-1498236873869700105430289008840483216507863095) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1498236873869700105430289008840483216507863095 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9032553722867873905647287879370117801605527567999 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH4)) = N3.frac (9032553722867873905647287879370117801605527567999) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9032553722867873905647287879370117801605527567999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9032553722867873905647287879370117801605527567999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH4)) = q11EdgeS003G031082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P00AtanDown ^ 2) 3 2 q11EdgeS003G031082P00AtanH4 q11EdgeS003G031082P00AtanH3 q11EdgeS003G031082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_91bb8eb77db8e170 : q11EdgeS003G031082P00AtanH2 = N3.frac (2730180424254088186326838145584749510853020789227353903529853690009719731) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanH2_exact : hsum (-q11EdgeS003G031082P00AtanDown ^ 2) 2 4 = q11EdgeS003G031082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge8 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (-451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P00AtanH2 = N3.frac (2730180424254088186326838145584749510853020789227353903529853690009719731) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_91bb8eb77db8e170
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P00AtanH3 = N3.frac (9032553722867873905647287879370117801605527567999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5887149892d23dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-451210236884269405921 : Int) * (9032553722867873905647287879370117801605527567999 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-582225814995014699465035175390513663523672750423834462901180522960297 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH3) = N3.frac (-582225814995014699465035175390513663523672750423834462901180522960297) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-582225814995014699465035175390513663523672750423834462901180522960297 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2730180424254088186326838145584749510853020789227353903529853690009719731 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH3)) = N3.frac (2730180424254088186326838145584749510853020789227353903529853690009719731) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2730180424254088186326838145584749510853020789227353903529853690009719731 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2730180424254088186326838145584749510853020789227353903529853690009719731 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH3)) = q11EdgeS003G031082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P00AtanDown ^ 2) 2 3 q11EdgeS003G031082P00AtanH3 q11EdgeS003G031082P00AtanH2 q11EdgeS003G031082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_28873dee7fac386f : q11EdgeS003G031082P00AtanH1 = N3.frac (1375478508889934594267336683141712261658096975344446578982223599982273137082582168431740200668589) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanH1_exact : hsum (-q11EdgeS003G031082P00AtanDown ^ 2) 1 5 = q11EdgeS003G031082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge8 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (-451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P00AtanH1 = N3.frac (1375478508889934594267336683141712261658096975344446578982223599982273137082582168431740200668589) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_28873dee7fac386f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P00AtanH2 = N3.frac (2730180424254088186326838145584749510853020789227353903529853690009719731) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_91bb8eb77db8e170
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-451210236884269405921 : Int) * (2730180424254088186326838145584749510853020789227353903529853690009719731 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-1231885355964482276329650912881874706927423830739776647705561309391920549471311075247081927251 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH2) = N3.frac (-1231885355964482276329650912881874706927423830739776647705561309391920549471311075247081927251) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-1231885355964482276329650912881874706927423830739776647705561309391920549471311075247081927251 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1375478508889934594267336683141712261658096975344446578982223599982273137082582168431740200668589 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH2)) = N3.frac (1375478508889934594267336683141712261658096975344446578982223599982273137082582168431740200668589) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1375478508889934594267336683141712261658096975344446578982223599982273137082582168431740200668589 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1375478508889934594267336683141712261658096975344446578982223599982273137082582168431740200668589 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH2)) = q11EdgeS003G031082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P00AtanDown ^ 2) 1 4 q11EdgeS003G031082P00AtanH2 q11EdgeS003G031082P00AtanH1 q11EdgeS003G031082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34f1e5ecc7aaf8eb : q11EdgeS003G031082P00AtanH0 = N3.frac (1247634926317951652394782855759808532152842683883318169799602732535408562995456229304837305779723963232791544210884615411) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanH0_exact : hsum (-q11EdgeS003G031082P00AtanDown ^ 2) 0 6 = q11EdgeS003G031082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge8 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (-451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P00AtanH0 = N3.frac (1247634926317951652394782855759808532152842683883318169799602732535408562995456229304837305779723963232791544210884615411) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34f1e5ecc7aaf8eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P00AtanH1 = N3.frac (1375478508889934594267336683141712261658096975344446578982223599982273137082582168431740200668589) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_28873dee7fac386f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-451210236884269405921 : Int) * (1375478508889934594267336683141712261658096975344446578982223599982273137082582168431740200668589 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-620629983825449050217134612741153192083456205027180640999202511095902725575402864766649175030164267962430522035315469 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH1) = N3.frac (-620629983825449050217134612741153192083456205027180640999202511095902725575402864766649175030164267962430522035315469) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-620629983825449050217134612741153192083456205027180640999202511095902725575402864766649175030164267962430522035315469 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247634926317951652394782855759808532152842683883318169799602732535408562995456229304837305779723963232791544210884615411 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH1)) = N3.frac (1247634926317951652394782855759808532152842683883318169799602732535408562995456229304837305779723963232791544210884615411) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247634926317951652394782855759808532152842683883318169799602732535408562995456229304837305779723963232791544210884615411 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247634926317951652394782855759808532152842683883318169799602732535408562995456229304837305779723963232791544210884615411 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P00AtanDown ^ 2)) * q11EdgeS003G031082P00AtanH1)) = q11EdgeS003G031082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P00AtanDown ^ 2) 0 5 q11EdgeS003G031082P00AtanH1 q11EdgeS003G031082P00AtanH0 q11EdgeS003G031082P00AtanH1_exact hBridge33
theorem q11EdgeS003G031082P00AtanP0_exact : (q11EdgeS003G031082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G031082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_05c3a8e39dd1f1ea : q11EdgeS003G031082P00AtanP1 = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanP1_exact : (q11EdgeS003G031082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G031082P00AtanP1 = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_05c3a8e39dd1f1ea
  have hBridge2 : q11EdgeS003G031082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge10 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (451210236884269405921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P00AtanP0 * (q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (451210236884269405921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (451210236884269405921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P00AtanP0 * (q11EdgeS003G031082P00AtanDown ^ 2)) = q11EdgeS003G031082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00AtanDown ^ 2) 0 q11EdgeS003G031082P00AtanP0 q11EdgeS003G031082P00AtanP1 q11EdgeS003G031082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21f6077ab0b4c2f4 : q11EdgeS003G031082P00AtanP2 = N3.frac (203590677869158511448320796959878269858241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanP2_exact : (q11EdgeS003G031082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G031082P00AtanP2 = N3.frac (203590677869158511448320796959878269858241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_21f6077ab0b4c2f4
  have hBridge2 : q11EdgeS003G031082P00AtanP1 = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_05c3a8e39dd1f1ea
  have hBridge3 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge10 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (451210236884269405921 : Int) * (451210236884269405921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (203590677869158511448320796959878269858241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P00AtanP1 * (q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (203590677869158511448320796959878269858241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203590677869158511448320796959878269858241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (203590677869158511448320796959878269858241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P00AtanP1 * (q11EdgeS003G031082P00AtanDown ^ 2)) = q11EdgeS003G031082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00AtanDown ^ 2) 1 q11EdgeS003G031082P00AtanP1 q11EdgeS003G031082P00AtanP2 q11EdgeS003G031082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b94ff7bd31d3ac07 : q11EdgeS003G031082P00AtanP3 = N3.frac (91862197988771996842420007686562065094749428714900089956044961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanP3_exact : (q11EdgeS003G031082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G031082P00AtanP3 = N3.frac (91862197988771996842420007686562065094749428714900089956044961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b94ff7bd31d3ac07
  have hBridge2 : q11EdgeS003G031082P00AtanP2 = N3.frac (203590677869158511448320796959878269858241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_21f6077ab0b4c2f4
  have hBridge3 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge10 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203590677869158511448320796959878269858241 : Int) * (451210236884269405921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (91862197988771996842420007686562065094749428714900089956044961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P00AtanP2 * (q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (91862197988771996842420007686562065094749428714900089956044961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91862197988771996842420007686562065094749428714900089956044961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (91862197988771996842420007686562065094749428714900089956044961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P00AtanP2 * (q11EdgeS003G031082P00AtanDown ^ 2)) = q11EdgeS003G031082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00AtanDown ^ 2) 2 q11EdgeS003G031082P00AtanP2 q11EdgeS003G031082P00AtanP3 q11EdgeS003G031082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d8bce8a7bf1e96b6 : q11EdgeS003G031082P00AtanP4 = N3.frac (41449164115223469287588281155543111469009742967544254211567117505722132666235614081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanP4_exact : (q11EdgeS003G031082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G031082P00AtanP4 = N3.frac (41449164115223469287588281155543111469009742967544254211567117505722132666235614081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d8bce8a7bf1e96b6
  have hBridge2 : q11EdgeS003G031082P00AtanP3 = N3.frac (91862197988771996842420007686562065094749428714900089956044961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b94ff7bd31d3ac07
  have hBridge3 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge10 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91862197988771996842420007686562065094749428714900089956044961 : Int) * (451210236884269405921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (41449164115223469287588281155543111469009742967544254211567117505722132666235614081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P00AtanP3 * (q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (41449164115223469287588281155543111469009742967544254211567117505722132666235614081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41449164115223469287588281155543111469009742967544254211567117505722132666235614081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (41449164115223469287588281155543111469009742967544254211567117505722132666235614081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P00AtanP3 * (q11EdgeS003G031082P00AtanDown ^ 2)) = q11EdgeS003G031082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00AtanDown ^ 2) 3 q11EdgeS003G031082P00AtanP3 q11EdgeS003G031082P00AtanP4 q11EdgeS003G031082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fe51aa36b4b96e8 : q11EdgeS003G031082P00AtanP5 = N3.frac (18702287159084940498082148990119238510359819385490110299316458275536072073958790231966247354818492373601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanP5_exact : (q11EdgeS003G031082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G031082P00AtanP5 = N3.frac (18702287159084940498082148990119238510359819385490110299316458275536072073958790231966247354818492373601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6fe51aa36b4b96e8
  have hBridge2 : q11EdgeS003G031082P00AtanP4 = N3.frac (41449164115223469287588281155543111469009742967544254211567117505722132666235614081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d8bce8a7bf1e96b6
  have hBridge3 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge10 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41449164115223469287588281155543111469009742967544254211567117505722132666235614081 : Int) * (451210236884269405921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18702287159084940498082148990119238510359819385490110299316458275536072073958790231966247354818492373601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P00AtanP4 * (q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (18702287159084940498082148990119238510359819385490110299316458275536072073958790231966247354818492373601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18702287159084940498082148990119238510359819385490110299316458275536072073958790231966247354818492373601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18702287159084940498082148990119238510359819385490110299316458275536072073958790231966247354818492373601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P00AtanP4 * (q11EdgeS003G031082P00AtanDown ^ 2)) = q11EdgeS003G031082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00AtanDown ^ 2) 4 q11EdgeS003G031082P00AtanP4 q11EdgeS003G031082P00AtanP5 q11EdgeS003G031082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bed8ee84c1d742ad : q11EdgeS003G031082P00AtanP6 = N3.frac (8438663419328345901713591145435599003747491686353150135776808898986112158690021775485363026058679013225793327825025453491521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanP6_exact : (q11EdgeS003G031082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G031082P00AtanP6 = N3.frac (8438663419328345901713591145435599003747491686353150135776808898986112158690021775485363026058679013225793327825025453491521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bed8ee84c1d742ad
  have hBridge2 : q11EdgeS003G031082P00AtanP5 = N3.frac (18702287159084940498082148990119238510359819385490110299316458275536072073958790231966247354818492373601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6fe51aa36b4b96e8
  have hBridge3 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21241709839 : Int) * (-21241709839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (451210236884269405921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P00AtanDown ^ 2) = (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanDown) := pow_two q11EdgeS003G031082P00AtanDown
  have hBridge10 : (q11EdgeS003G031082P00AtanDown ^ 2) = N3.frac (451210236884269405921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18702287159084940498082148990119238510359819385490110299316458275536072073958790231966247354818492373601 : Int) * (451210236884269405921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8438663419328345901713591145435599003747491686353150135776808898986112158690021775485363026058679013225793327825025453491521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P00AtanP5 * (q11EdgeS003G031082P00AtanDown ^ 2)) = N3.frac (8438663419328345901713591145435599003747491686353150135776808898986112158690021775485363026058679013225793327825025453491521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8438663419328345901713591145435599003747491686353150135776808898986112158690021775485363026058679013225793327825025453491521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8438663419328345901713591145435599003747491686353150135776808898986112158690021775485363026058679013225793327825025453491521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P00AtanP5 * (q11EdgeS003G031082P00AtanDown ^ 2)) = q11EdgeS003G031082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P00AtanDown ^ 2) 5 q11EdgeS003G031082P00AtanP5 q11EdgeS003G031082P00AtanP6 q11EdgeS003G031082P00AtanP5_exact hBridge19
def q11EdgeS003G031082P00AtanSeries : QI := ⟨((-104126197755251026629309156579192638728204401383267282209194176719824846281275376514683510638242302868980830207654874004944551667603537479795657244476214593 : Rat) / (6435 * 2 ^ 507)), ((-104126197752798822848177741933802889723703173858573020977203171761501892583797190955702649638611113003629427543450853145158142222961112464775844318866535103 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G031082P00AtanShifted : QI := ⟨((53061650781920879661319246991301833905159779756668240004783337424969817116787351331374591923652313054204804426226295467598701459780529505803930180792986045855442962915471 : Rat) / (613689422607421875 * 2 ^ 507)), ((53061650782154740038299443695900598064885556019300626686472276748327633518181373360023703477843558566221473364242998341983628649856098884999864196577546177987051094630257 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G031082P00AtanPositive : QI := ⟨((350840640276377921268427827297845887302884965987045748834729284472944289510988228561861863411454142178175095169480723309980468996972376551089417541330778043265127332618383 : Rat) / (613689422607421875 * 2 ^ 507)), ((350840640276611781646693684925406789703182939252796153127777726455377247631152085792763088062560919963182110972983094717767859310360986033858612851419096262817278010417009 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G031082P00AtanValue : QI := ⟨((1500214234525 : Rat) / 1099511627776), ((1500214234527 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f085dd1dfe8c8000 : q11EdgeS003G031082P00AtanSeries.lo = N3.frac (-104126197755251026629309156579192638728204401383267282209194176719824846281275376514683510638242302868980830207654874004944551667603537479795657244476214593) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c6cec8786364916 : q11EdgeS003G031082P00AtanSeries.hi = N3.frac (-104126197752798822848177741933802889723703173858573020977203171761501892583797190955702649638611113003629427543450853145158142222961112464775844318866535103) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanSeries_exact : atser q11EdgeS003G031082P00AtanRatio = q11EdgeS003G031082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082P00AtanRatio q11EdgeS003G031082P00AtanDown q11EdgeS003G031082P00AtanUp q11EdgeS003G031082P00AtanH0 q11EdgeS003G031082P00AtanP6 q11EdgeS003G031082P00AtanSeries
    q11EdgeS003G031082P00AtanDown_exact q11EdgeS003G031082P00AtanUp_exact q11EdgeS003G031082P00AtanH0_exact q11EdgeS003G031082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P00AtanDown = N3.frac (-21241709839) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G031082P00AtanUp = N3.frac (-42483419677) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P00AtanH0 = N3.frac (1247634926317951652394782855759808532152842683883318169799602732535408562995456229304837305779723963232791544210884615411) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34f1e5ecc7aaf8eb
  have hBridge7 : q11EdgeS003G031082P00AtanP6 = N3.frac (8438663419328345901713591145435599003747491686353150135776808898986112158690021775485363026058679013225793327825025453491521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bed8ee84c1d742ad
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21241709839 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21241709838 rfl
  have hBridge11 : q11EdgeS003G031082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-21241709839 : Int) * (1247634926317951652394782855759808532152842683883318169799602732535408562995456229304837305779723963232791544210884615411 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-26501899089848073657000566899461642718187186290063446295399694021988673488465433898318402728475414076506062392100351226069569728829 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanH0) = N3.frac (-26501899089848073657000566899461642718187186290063446295399694021988673488465433898318402728475414076506062392100351226069569728829) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G031082P00AtanDown) = N3.frac (21241709839) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21241709839) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21241709839 : Int) * (8438663419328345901713591145435599003747491686353150135776808898986112158690021775485363026058679013225793327825025453491521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (179251639782356307912024915994022643298761692025578411267774427497616055765603364899451684791117455386581145260241395645856278528775119 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G031082P00AtanDown) * q11EdgeS003G031082P00AtanP6) = N3.frac (179251639782356307912024915994022643298761692025578411267774427497616055765603364899451684791117455386581145260241395645856278528775119) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (179251639782356307912024915994022643298761692025578411267774427497616055765603364899451684791117455386581145260241395645856278528775119 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (179251639782356307912024915994022643298761692025578411267774427497616055765603364899451684791117455386581145260241395645856278528775119 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G031082P00AtanDown) * q11EdgeS003G031082P00AtanP6) / (13 : Rat)) = N3.frac (179251639782356307912024915994022643298761692025578411267774427497616055765603364899451684791117455386581145260241395645856278528775119) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-26501899089848073657000566899461642718187186290063446295399694021988673488465433898318402728475414076506062392100351226069569728829 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (179251639782356307912024915994022643298761692025578411267774427497616055765603364899451684791117455386581145260241395645856278528775119 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-104126197755251026629309156579192638728204401383267282209194176719824846281275376514683510638242302868980830207654874004944551667603537479795657244476214593 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanH0) - (((-q11EdgeS003G031082P00AtanDown) * q11EdgeS003G031082P00AtanP6) / (13 : Rat))) = N3.frac (-104126197755251026629309156579192638728204401383267282209194176719824846281275376514683510638242302868980830207654874004944551667603537479795657244476214593) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-26501899089848073657000566899461642718187186290063446295399694021988673488465433898318402728475414076506062392100351226069569728829 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (179251639782356307912024915994022643298761692025578411267774427497616055765603364899451684791117455386581145260241395645856278528775119 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-104126197755251026451850033194659893895299734549184865343420101614502219126178693292043615430294971618523662264448593172229217859964555790397941500988846783 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanH0) + (((-q11EdgeS003G031082P00AtanDown) * q11EdgeS003G031082P00AtanP6) / (13 : Rat))) = N3.frac (-104126197755251026451850033194659893895299734549184865343420101614502219126178693292043615430294971618523662264448593172229217859964555790397941500988846783) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-42483419677 : Int) * 549755813888 - (-21241709839 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G031082P00AtanUp - q11EdgeS003G031082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-104126197755251026451850033194659893895299734549184865343420101614502219126178693292043615430294971618523662264448593172229217859964555790397941500988846783 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-104126197752798822848177741933802889723703173858573020977203171761501892583797190955702649638611113003629427543450853145158142222961112464775844318866535103 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanH0) + (((-q11EdgeS003G031082P00AtanDown) * q11EdgeS003G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P00AtanUp - q11EdgeS003G031082P00AtanDown)) = N3.frac (-104126197752798822848177741933802889723703173858573020977203171761501892583797190955702649638611113003629427543450853145158142222961112464775844318866535103) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G031082P00AtanSeries.lo = N3.frac (-104126197755251026629309156579192638728204401383267282209194176719824846281275376514683510638242302868980830207654874004944551667603537479795657244476214593) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f085dd1dfe8c8000
  have hBridge53 : q11EdgeS003G031082P00AtanSeries.hi = N3.frac (-104126197752798822848177741933802889723703173858573020977203171761501892583797190955702649638611113003629427543450853145158142222961112464775844318866535103) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c6cec8786364916
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-104126197755251026629309156579192638728204401383267282209194176719824846281275376514683510638242302868980830207654874004944551667603537479795657244476214593 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-104126197755251026629309156579192638728204401383267282209194176719824846281275376514683510638242302868980830207654874004944551667603537479795657244476214593 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanH0) - (((-q11EdgeS003G031082P00AtanDown) * q11EdgeS003G031082P00AtanP6) / (13 : Rat))) = q11EdgeS003G031082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-104126197752798822848177741933802889723703173858573020977203171761501892583797190955702649638611113003629427543450853145158142222961112464775844318866535103 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-104126197752798822848177741933802889723703173858573020977203171761501892583797190955702649638611113003629427543450853145158142222961112464775844318866535103 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G031082P00AtanDown * q11EdgeS003G031082P00AtanH0) + (((-q11EdgeS003G031082P00AtanDown) * q11EdgeS003G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P00AtanUp - q11EdgeS003G031082P00AtanDown)) = q11EdgeS003G031082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ba63faa1496e13ac : q11EdgeS003G031082P00AtanShifted.lo = N3.frac (53061650781920879661319246991301833905159779756668240004783337424969817116787351331374591923652313054204804426226295467598701459780529505803930180792986045855442962915471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_829a4a51998b4b12 : q11EdgeS003G031082P00AtanShifted.hi = N3.frac (53061650782154740038299443695900598064885556019300626686472276748327633518181373360023703477843558566221473364242998341983628649856098884999864196577546177987051094630257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanShifted_exact : atanS q11EdgeS003G031082P00AtanReduced = q11EdgeS003G031082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082P00AtanReduced q11EdgeS003G031082P00AtanRatio q11EdgeS003G031082P00AtanIndex q11EdgeS003G031082P00AtanSeries q11EdgeS003G031082P00AtanShifted
    q11EdgeS003G031082P00AtanIndex_exact q11EdgeS003G031082P00AtanRatio_exact q11EdgeS003G031082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082P00AtanSeries.lo = N3.frac (-104126197755251026629309156579192638728204401383267282209194176719824846281275376514683510638242302868980830207654874004944551667603537479795657244476214593) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f085dd1dfe8c8000
  have hBridge9 : q11EdgeS003G031082P00AtanSeries.hi = N3.frac (-104126197752798822848177741933802889723703173858573020977203171761501892583797190955702649638611113003629427543450853145158142222961112464775844318866535103) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c6cec8786364916
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-104126197755251026629309156579192638728204401383267282209194176719824846281275376514683510638242302868980830207654874004944551667603537479795657244476214593 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (53061650781920879661319246991301833905159779756668240004783337424969817116787351331374591923652313054204804426226295467598701459780529505803930180792986045855442962915471 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G031082P00AtanSeries.lo) = N3.frac (53061650781920879661319246991301833905159779756668240004783337424969817116787351331374591923652313054204804426226295467598701459780529505803930180792986045855442962915471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-104126197752798822848177741933802889723703173858573020977203171761501892583797190955702649638611113003629427543450853145158142222961112464775844318866535103 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (53061650782154740038299443695900598064885556019300626686472276748327633518181373360023703477843558566221473364242998341983628649856098884999864196577546177987051094630257 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G031082P00AtanSeries.hi) = N3.frac (53061650782154740038299443695900598064885556019300626686472276748327633518181373360023703477843558566221473364242998341983628649856098884999864196577546177987051094630257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082P00AtanShifted.lo = N3.frac (53061650781920879661319246991301833905159779756668240004783337424969817116787351331374591923652313054204804426226295467598701459780529505803930180792986045855442962915471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba63faa1496e13ac
  have hBridge21 : q11EdgeS003G031082P00AtanShifted.hi = N3.frac (53061650782154740038299443695900598064885556019300626686472276748327633518181373360023703477843558566221473364242998341983628649856098884999864196577546177987051094630257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_829a4a51998b4b12
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (53061650781920879661319246991301833905159779756668240004783337424969817116787351331374591923652313054204804426226295467598701459780529505803930180792986045855442962915471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (53061650781920879661319246991301833905159779756668240004783337424969817116787351331374591923652313054204804426226295467598701459780529505803930180792986045855442962915471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G031082P00AtanSeries.lo) = q11EdgeS003G031082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (53061650782154740038299443695900598064885556019300626686472276748327633518181373360023703477843558566221473364242998341983628649856098884999864196577546177987051094630257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (53061650782154740038299443695900598064885556019300626686472276748327633518181373360023703477843558566221473364242998341983628649856098884999864196577546177987051094630257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G031082P00AtanSeries.hi) = q11EdgeS003G031082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1bebbf4eba057f7c : q11EdgeS003G031082P00AtanPositive.lo = N3.frac (350840640276377921268427827297845887302884965987045748834729284472944289510988228561861863411454142178175095169480723309980468996972376551089417541330778043265127332618383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8816b5f218406243 : q11EdgeS003G031082P00AtanPositive.hi = N3.frac (350840640276611781646693684925406789703182939252796153127777726455377247631152085792763088062560919963182110972983094717767859310360986033858612851419096262817278010417009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P00AtanPositive_exact : atanP q11EdgeS003G031082P00AtanMagnitude = q11EdgeS003G031082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082P00AtanMagnitude q11EdgeS003G031082P00AtanReduced q11EdgeS003G031082P00AtanShifted q11EdgeS003G031082P00AtanPositive
    q11EdgeS003G031082P00AtanReduced_exact q11EdgeS003G031082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P00AtanMagnitude = N3.frac (2676336294126444366471) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (1 : Int) * 560262680825000000000 < (2676336294126444366471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2116073613301444366470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS003G031082P00AtanShifted.lo = N3.frac (53061650781920879661319246991301833905159779756668240004783337424969817116787351331374591923652313054204804426226295467598701459780529505803930180792986045855442962915471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba63faa1496e13ac
  have hBridge24 : q11EdgeS003G031082P00AtanShifted.hi = N3.frac (53061650782154740038299443695900598064885556019300626686472276748327633518181373360023703477843558566221473364242998341983628649856098884999864196577546177987051094630257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_829a4a51998b4b12
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (53061650782154740038299443695900598064885556019300626686472276748327633518181373360023703477843558566221473364242998341983628649856098884999864196577546177987051094630257 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (350840640276377921268427827297845887302884965987045748834729284472944289510988228561861863411454142178175095169480723309980468996972376551089417541330778043265127332618383 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P00AtanShifted.hi) = N3.frac (350840640276377921268427827297845887302884965987045748834729284472944289510988228561861863411454142178175095169480723309980468996972376551089417541330778043265127332618383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (53061650781920879661319246991301833905159779756668240004783337424969817116787351331374591923652313054204804426226295467598701459780529505803930180792986045855442962915471 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (350840640276611781646693684925406789703182939252796153127777726455377247631152085792763088062560919963182110972983094717767859310360986033858612851419096262817278010417009 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P00AtanShifted.lo) = N3.frac (350840640276611781646693684925406789703182939252796153127777726455377247631152085792763088062560919963182110972983094717767859310360986033858612851419096262817278010417009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082P00AtanPositive.lo = N3.frac (350840640276377921268427827297845887302884965987045748834729284472944289510988228561861863411454142178175095169480723309980468996972376551089417541330778043265127332618383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bebbf4eba057f7c
  have hBridge46 : q11EdgeS003G031082P00AtanPositive.hi = N3.frac (350840640276611781646693684925406789703182939252796153127777726455377247631152085792763088062560919963182110972983094717767859310360986033858612851419096262817278010417009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8816b5f218406243
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (350840640276377921268427827297845887302884965987045748834729284472944289510988228561861863411454142178175095169480723309980468996972376551089417541330778043265127332618383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (350840640276377921268427827297845887302884965987045748834729284472944289510988228561861863411454142178175095169480723309980468996972376551089417541330778043265127332618383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P00AtanShifted.hi) = q11EdgeS003G031082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (350840640276611781646693684925406789703182939252796153127777726455377247631152085792763088062560919963182110972983094717767859310360986033858612851419096262817278010417009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (350840640276611781646693684925406789703182939252796153127777726455377247631152085792763088062560919963182110972983094717767859310360986033858612851419096262817278010417009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P00AtanShifted.lo) = q11EdgeS003G031082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082P00AtanValue_exact : atanI q11EdgeS003G031082P00AtanArgument = q11EdgeS003G031082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082P00AtanArgument q11EdgeS003G031082P00AtanMagnitude q11EdgeS003G031082P00AtanPositive q11EdgeS003G031082P00AtanValue
    q11EdgeS003G031082P00AtanMagnitude_exact q11EdgeS003G031082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P00AtanArgument = N3.frac (2676336294126444366471) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (2676336294126444366471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2676336294126444366471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P00AtanPositive.lo = N3.frac (350840640276377921268427827297845887302884965987045748834729284472944289510988228561861863411454142178175095169480723309980468996972376551089417541330778043265127332618383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bebbf4eba057f7c
  have hBridge10 : q11EdgeS003G031082P00AtanPositive.hi = N3.frac (350840640276611781646693684925406789703182939252796153127777726455377247631152085792763088062560919963182110972983094717767859310360986033858612851419096262817278010417009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8816b5f218406243
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1500214234525 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (350840640276377921268427827297845887302884965987045748834729284472944289510988228561861863411454142178175095169480723309980468996972376551089417541330778043265127332618383 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184511507746486022590373314549054039471910214617822249732256841017992722998161849021448070251915452816836496653110115284363367318084800323819109083800307423147272551006208 rfl
  have hInt13 : (350840640276377921268427827297845887302884965987045748834729284472944289510988228561861863411454142178175095169480723309980468996972376551089417541330778043265127332618383 : Int) * 1099511627776 < ((1500214234525 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 72620676845941625524066086074549482799990317197206094021710199432429896384944605576621302845218253863656128009497905430288891542666817160289400132967692576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS003G031082P00AtanPositive.lo) = N3.frac (1500214234525) 1099511627776 := root129_rdn_cert (1500214234525 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1500214234527 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (350840640276611781646693684925406789703182939252796153127777726455377247631152085792763088062560919963182110972983094717767859310360986033858612851419096262817278010417009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 184511528333462586640087272652540650058967337182584871303847980059769775406128798033649619534161459825392820442936300570675887314080542344582439769095648891136250147241983 rfl
  have hInt17 : (350840640276611781646693684925406789703182939252796153127777726455377247631152085792763088062560919963182110972983094717767859310360986033858612851419096262817278010417009 : Int) * 1099511627776 ≤ (1500214234527 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 72620656258965061474352127971062872212933194632443472450119060390652843976977656564419753562972246855099804219671720143976371546671075139526069447672351108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS003G031082P00AtanPositive.hi) = N3.frac (1500214234527) 1099511627776 := root129_rup_cert (1500214234527 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082P00AtanValue.lo = N3.frac (1500214234525) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G031082P00AtanValue.hi = N3.frac (1500214234527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1500214234525 : Int) * 1099511627776 = (1500214234525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082P00AtanPositive.lo) = q11EdgeS003G031082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1500214234527 : Int) * 1099511627776 = (1500214234527 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082P00AtanPositive.hi) = q11EdgeS003G031082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082P00 : EV := ⟨⟨((34902350107 : Rat) / 549755813888), ((34902350109 : Rat) / 549755813888)⟩, ⟨((1638618679583 : Rat) / 2199023255552), ((1638618679585 : Rat) / 2199023255552)⟩, ⟨((1500214234525 : Rat) / 1099511627776), ((1500214234527 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G031082P00AtU_exact : edge q11EdgeS003G031082P00U q11EdgeS003G031082Y = q11EdgeS003G031082P00 := by
  refine q11Edge082_exact q11EdgeS003G031082P00U q11EdgeS003G031082Y q11EdgeS003G031082P00LogArgument q11EdgeS003G031082P00AtanArgument q11EdgeS003G031082P00LogValue q11EdgeS003G031082P00AtanValue q11EdgeS003G031082P00
    q11EdgeS003G031082P00LogArgument_exact q11EdgeS003G031082P00AtanArgument_exact q11EdgeS003G031082P00LogValue_exact q11EdgeS003G031082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P00U = N3.frac (2676336294126444366471) (1297885322022877645000) := rfl
  have hBridge5 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (1297885322022877645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1297885322022877644999 rfl
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (2676336294126444366471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2676336294126444366471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082P00LogValue.lo = N3.frac (1638618679583) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G031082P00LogValue.hi = N3.frac (1638618679585) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1638618679583 : Int) * (2199023255552 : Int) = (1638618679583 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.lo) = N3.frac (1638618679583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1638618679585 : Int) * (2199023255552 : Int) = (1638618679585 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.hi) = N3.frac (1638618679585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082P00AtanValue.lo = N3.frac (1500214234525) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G031082P00AtanValue.hi = N3.frac (1500214234527) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1638618679583 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-560404575969 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.lo) - (1 : Rat)) = N3.frac (-560404575969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2676336294126444366471 : Int) * (-560404575969 : Int) * (2854080006167904281131262935040000 : Int) = (-1499831106060374920461849595935399 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1499831106060374920461849595935399) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (1500214234525 : Int) * (4459500009637350439267598336 : Int) = (2626606402646255532759765625 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082P00AtanValue.lo) = N3.frac (2626606402646255532759765625) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1499831106060374920461849595935399 : Int) * 4459500009637350439267598336 + (2626606402646255532759765625 : Int) * 2854080006167904281131262935040000) * (2854080006167904281131262935040000 : Int) = (181196991633228620504400404064601 : Int) * 2854080006167904281131262935040000 * 4459500009637350439267598336 := rfl
  have hBridge57 : ((q11EdgeS003G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P00AtanValue.lo)) = N3.frac (181196991633228620504400404064601) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1638618679585 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-560404575967 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.hi) - (1 : Rat)) = N3.frac (-560404575967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2676336294126444366471 : Int) * (-560404575967 : Int) * (2854080006167904281131262935040000 : Int) = (-1499831106055022247873596707202457 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1499831106055022247873596707202457) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (1500214234527 : Int) * (4459500009637350439267598336 : Int) = (2626606402649757174514921875 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082P00AtanValue.hi) = N3.frac (2626606402649757174514921875) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1499831106055022247873596707202457 : Int) * 4459500009637350439267598336 + (2626606402649757174514921875 : Int) * 2854080006167904281131262935040000) * (2854080006167904281131262935040000 : Int) = (181196991640822343815953292797543 : Int) * 2854080006167904281131262935040000 * 4459500009637350439267598336 := rfl
  have hBridge77 : ((q11EdgeS003G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P00AtanValue.hi)) = N3.frac (181196991640822343815953292797543) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2854080006167904281131262935040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (69804700214 : Int) * 2854080006167904281131262935040000 ≤ (181196991633228620504400404064601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443624008129272480264616071397376 rfl
  have hInt80 : (181196991633228620504400404064601 : Int) * 1099511627776 < ((69804700214 : Int)+1) * 2854080006167904281131262935040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1410455998038631800866646863642623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P00AtanValue.lo))) = N3.frac (69804700214) 1099511627776 := root129_rdn_cert (69804700214 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2854080006167904281131262935040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((69804700218 : Int)-1) * 2854080006167904281131262935040000 < (181196991640822343815953292797543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230771068791633513942895839674367 rfl
  have hInt84 : (181196991640822343815953292797543 : Int) * 1099511627776 ≤ (69804700218 : Int) * 2854080006167904281131262935040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1623308937376270767188367095365632 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P00AtanValue.hi))) = N3.frac (69804700218) 1099511627776 := root129_rup_cert (69804700218 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082P00.g.lo = N3.frac (34902350107) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (69804700214 : Int) * 549755813888 = (34902350107 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P00AtanValue.lo))) = q11EdgeS003G031082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082P00.g.hi = N3.frac (34902350109) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (69804700218 : Int) * 549755813888 = (34902350109 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P00AtanValue.hi))) = q11EdgeS003G031082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082P00.l.lo = N3.frac (1638618679583) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1638618679583 : Int) * 2199023255552 = (1638618679583 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.lo) = q11EdgeS003G031082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082P00.l.hi = N3.frac (1638618679585) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1638618679585 : Int) * 2199023255552 = (1638618679585 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P00LogValue.hi) = q11EdgeS003G031082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082P00.a.lo = N3.frac (1500214234525) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1500214234525 : Int) * 1099511627776 = (1500214234525 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G031082P00AtanValue.lo = q11EdgeS003G031082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082P00.a.hi = N3.frac (1500214234527) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1500214234527 : Int) * 1099511627776 = (1500214234527 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G031082P00AtanValue.hi = q11EdgeS003G031082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082P00_exact : edge (q11EdgeS003G031082X - pinnedEdge 0) q11EdgeS003G031082Y = q11EdgeS003G031082P00 := by
  rw [q11EdgeS003G031082P00U_exact]
  exact q11EdgeS003G031082P00AtU_exact

end Li2Lean.P0.Q11Data
end
