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
def q11EdgeS003G031082P02U : Rat := ((2351864963620724955221 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082P02LogArgument : Rat := ((5845163078631929739753952113680112455158841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082P02AtanArgument : Rat := ((2351864963620724955221 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082P02U_exact : q11EdgeS003G031082X - pinnedEdge 2 = q11EdgeS003G031082P02U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 32 - (16 : Int) * 1297885322022877645000) * (1297885322022877645000 : Int) = (2351864963620724955221 : Int) * 1297885322022877645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G031082X - pinnedEdge 2) = N3.frac (2351864963620724955221) (1297885322022877645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082P02U = N3.frac (2351864963620724955221) (1297885322022877645000) := rfl
  have hInt9 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2351864963620724955221 : Int) * 1297885322022877645000 = (2351864963620724955221 : Int) * 1297885322022877645000 := rfl
  have hBridge12 : (q11EdgeS003G031082X - pinnedEdge 2) = q11EdgeS003G031082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082P02LogArgument_exact : q11EdgeS003G031082P02U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082P02LogArgument := by
  have hBridge1 : q11EdgeS003G031082P02U = N3.frac (2351864963620724955221) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2351864963620724955221 : Int) * (2351864963620724955221 : Int) * (1684506309122428803295376766640746025000000 : Int) = (5531268807106713917073327113680112455158841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082P02U * q11EdgeS003G031082P02U) = N3.frac (5531268807106713917073327113680112455158841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02U ^ 2) = (q11EdgeS003G031082P02U * q11EdgeS003G031082P02U) := pow_two q11EdgeS003G031082P02U
  have hBridge8 : (q11EdgeS003G031082P02U ^ 2) = N3.frac (5531268807106713917073327113680112455158841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5531268807106713917073327113680112455158841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (5845163078631929739753952113680112455158841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082P02U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (5845163078631929739753952113680112455158841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082P02LogArgument = N3.frac (5845163078631929739753952113680112455158841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5845163078631929739753952113680112455158841 : Int) * 1684506309122428803295376766640746025000000 = (5845163078631929739753952113680112455158841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082P02U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082P02AtanArgument_exact : q11EdgeS003G031082P02U / q11EdgeS003G031082Y = q11EdgeS003G031082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G031082P02U = N3.frac (2351864963620724955221) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2351864963620724955221 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (2351864963620724955221 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082P02U / q11EdgeS003G031082Y) = N3.frac (2351864963620724955221) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082P02AtanArgument = N3.frac (2351864963620724955221) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2351864963620724955221 : Int) * 560262680825000000000 = (2351864963620724955221 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082P02U / q11EdgeS003G031082Y) = q11EdgeS003G031082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082P02LogK : Int := 2
def q11EdgeS003G031082P02LogDown : Rat := ((238453573029 : Rat) / 274877906944)
def q11EdgeS003G031082P02LogUp : Rat := ((953814292117 : Rat) / 1099511627776)
def q11EdgeS003G031082P02LogY : Rat := ((-36424333915 : Rat) / 513331479973)
theorem q11EdgeS003G031082P02LogK_exact : logRed q11EdgeS003G031082P02LogArgument = q11EdgeS003G031082P02LogK := by
  have hBridge1 : q11EdgeS003G031082P02LogArgument = N3.frac (5845163078631929739753952113680112455158841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (304750759647803488714711939517554780842761 : Int) * 5845163078631929739753952113680112455158841 + (-1057471781988386307362540060936688221165124 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082P02LogArgument.num = (5845163078631929739753952113680112455158841 : Int) ∧ q11EdgeS003G031082P02LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (304750759647803488714711939517554780842761) (-1057471781988386307362540060936688221165124) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5845163078631929739753952113680112455158841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5845163078631929739753952113680112455158841 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5845163078631929739753952113680112455158841 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5845163078631929739753952113680112455158841 : Int) * 1 * (6738025236489715213181507066562984100000000 : Int) = (5845163078631929739753952113680112455158841 : Int) * 1684506309122428803295376766640746025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082P02LogArgument / pow2z (2 : Int)) = N3.frac (5845163078631929739753952113680112455158841) (6738025236489715213181507066562984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (5845163078631929739753952113680112455158841 : Int) * 3 ≤ (4 : Int) * 6738025236489715213181507066562984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9416611710063071633464171925211599034523477 rfl
  have hBridge42 : (q11EdgeS003G031082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6738025236489715213181507066562984100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6738025236489715213181507066562984099999999 rfl
  have hInt45 : (2 : Int) * 6738025236489715213181507066562984100000000 ≤ (5845163078631929739753952113680112455158841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4059438762916358792898842207914369165476523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G031082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G031082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5845163078631929739753952113680112455158841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G031082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G031082P02LogDown_exact : rdn (q11EdgeS003G031082P02LogArgument / pow2z q11EdgeS003G031082P02LogK) = q11EdgeS003G031082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G031082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P02LogArgument = N3.frac (5845163078631929739753952113680112455158841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6738025236489715213181507066562984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5845163078631929739753952113680112455158841 : Int) * 1 * (6738025236489715213181507066562984100000000 : Int) = (5845163078631929739753952113680112455158841 : Int) * 1684506309122428803295376766640746025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P02LogArgument / pow2z q11EdgeS003G031082P02LogK) = N3.frac (5845163078631929739753952113680112455158841) (6738025236489715213181507066562984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6738025236489715213181507066562984100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (953814292116 : Int) * 6738025236489715213181507066562984100000000 ≤ (5845163078631929739753952113680112455158841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587342549776751325751870860365720947567616 rfl
  have hInt18 : (5845163078631929739753952113680112455158841 : Int) * 1099511627776 < ((953814292116 : Int)+1) * 6738025236489715213181507066562984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150682686712963887429636206197263152432383 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082P02LogArgument / pow2z q11EdgeS003G031082P02LogK)) = N3.frac (953814292116) 1099511627776 := root129_rdn_cert (953814292116 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P02LogDown = N3.frac (238453573029) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (953814292116 : Int) * 274877906944 = (238453573029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082P02LogArgument / pow2z q11EdgeS003G031082P02LogK)) = q11EdgeS003G031082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P02LogUp_exact : rup (q11EdgeS003G031082P02LogArgument / pow2z q11EdgeS003G031082P02LogK) = q11EdgeS003G031082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G031082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P02LogArgument = N3.frac (5845163078631929739753952113680112455158841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6738025236489715213181507066562984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5845163078631929739753952113680112455158841 : Int) * 1 * (6738025236489715213181507066562984100000000 : Int) = (5845163078631929739753952113680112455158841 : Int) * 1684506309122428803295376766640746025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P02LogArgument / pow2z q11EdgeS003G031082P02LogK) = N3.frac (5845163078631929739753952113680112455158841) (6738025236489715213181507066562984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6738025236489715213181507066562984100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((953814292117 : Int)-1) * 6738025236489715213181507066562984100000000 < (5845163078631929739753952113680112455158841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587342549776751325751870860365720947567615 rfl
  have hInt18 : (5845163078631929739753952113680112455158841 : Int) * 1099511627776 ≤ (953814292117 : Int) * 6738025236489715213181507066562984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6150682686712963887429636206197263152432384 rfl
  have hBridge19 : (rup (q11EdgeS003G031082P02LogArgument / pow2z q11EdgeS003G031082P02LogK)) = N3.frac (953814292117) 1099511627776 := root129_rup_cert (953814292117 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P02LogUp = N3.frac (953814292117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (953814292117 : Int) * 1099511627776 = (953814292117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082P02LogArgument / pow2z q11EdgeS003G031082P02LogK)) = q11EdgeS003G031082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P02LogY_exact : logCoordinate q11EdgeS003G031082P02LogDown = q11EdgeS003G031082P02LogY := by
  have hBridge1 : q11EdgeS003G031082P02LogDown = N3.frac (238453573029) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((238453573029 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-36424333915 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082P02LogDown - (1 : Rat)) = N3.frac (-36424333915) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((238453573029 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (513331479973 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082P02LogDown + (1 : Rat)) = N3.frac (513331479973) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-36424333915 : Int) * 274877906944 * (513331479973 : Int) = (-36424333915 : Int) * 274877906944 * (513331479973 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082P02LogDown - (1 : Rat)) / (q11EdgeS003G031082P02LogDown + (1 : Rat))) = N3.frac (-36424333915) (513331479973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082P02LogDown = ((q11EdgeS003G031082P02LogDown - (1 : Rat)) / (q11EdgeS003G031082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082P02LogDown = N3.frac (-36424333915) (513331479973) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt23 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-36424333915 : Int) * 513331479973 = (-36424333915 : Int) * 513331479973 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082P02LogDown = q11EdgeS003G031082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082P02LogH0 : Rat := ((881947394734123426234761622870268951054749380867292270701357677880210686918464513153620377429877591519219773408669912732 : Rat) / 880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757)
def q11EdgeS003G031082P02LogH1 : Rat := ((1117145851092631362865344848090009710503884477814290747032898148873922342276849023007098664171751 : Rat) / 3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333)
def q11EdgeS003G031082P02LogH2 : Rat := ((12725820899327111017953543423553763805470657821612952886432409596525062752 : Rat) / 63400199966010037078709375245182542927734008928187265310120014448247594385)
def q11EdgeS003G031082P02LogH3 : Rat := ((6901303750074658336507963639059566348343303432959 : Rat) / 48119912292633432402560973052797188770093399808613)
def q11EdgeS003G031082P02LogH4 : Rat := ((2910541880554338273933044 : Rat) / 26087411624795779507992171)
def q11EdgeS003G031082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P02LogP1 : Rat := ((1326732101151419227225 : Rat) / 263509208331270500080729)
def q11EdgeS003G031082P02LogP2 : Rat := ((1760218068225659699958969081823416181200625 : Rat) / 69437102875372918329813813929000272395517171441)
def q11EdgeS003G031082P02LogP3 : Rat := ((2335337816141721695475804382405234323659071380830084210187015625 : Rat) / 18297316007506504207419733115492797381741416718091562860063496233260489)
def q11EdgeS003G031082P02LogP4 : Rat := ((3098367647708073186225394773143467045894582748881170871034749873214270503666500390625 : Rat) / 4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481)
def q11EdgeS003G031082P02LogP5 : Rat := ((4110703819383312207897479751179043199443921159088082557717336869944314690435055833078519971393598134765625 : Rat) / 1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649)
def q11EdgeS003G031082P02LogP6 : Rat := ((5453802715501585925604649213467474137116611554949977107494719856182544991078034688680461352911966438102426534706537343994140625 : Rat) / 334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121)
theorem q11EdgeS003G031082P02LogH6_exact : hsum (q11EdgeS003G031082P02LogY ^ 2) 6 0 = q11EdgeS003G031082P02LogH6 := by
  have hBridge1 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt2 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge6 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge8 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082P02LogH5_exact : hsum (q11EdgeS003G031082P02LogY ^ 2) 5 1 = q11EdgeS003G031082P02LogH5 := by
  have hBridge1 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt2 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge6 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge8 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1326732101151419227225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 263509208331270500080729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH6)) = q11EdgeS003G031082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 5 0 q11EdgeS003G031082P02LogH6 q11EdgeS003G031082P02LogH5 q11EdgeS003G031082P02LogH6_exact hBridge32
theorem q11EdgeS003G031082P02LogH4_exact : hsum (q11EdgeS003G031082P02LogY ^ 2) 4 2 = q11EdgeS003G031082P02LogH4 := by
  have hBridge1 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt2 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge6 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge8 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P02LogH4 = N3.frac (2910541880554338273933044) (26087411624795779507992171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2898601291643975500888019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1326732101151419227225 : Int) * (1 : Int) * (2898601291643975500888019 : Int) = (1326732101151419227225 : Int) * 263509208331270500080729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH5) = N3.frac (1326732101151419227225) (2898601291643975500888019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2898601291643975500888019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26087411624795779507992171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2898601291643975500888019 + (1326732101151419227225 : Int) * 9) * (26087411624795779507992171 : Int) = (2910541880554338273933044 : Int) * 9 * 2898601291643975500888019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH5)) = N3.frac (2910541880554338273933044) (26087411624795779507992171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26087411624795779507992171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26087411624795779507992171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2910541880554338273933044 : Int) * 26087411624795779507992171 = (2910541880554338273933044 : Int) * 26087411624795779507992171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH5)) = q11EdgeS003G031082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 4 1 q11EdgeS003G031082P02LogH5 q11EdgeS003G031082P02LogH4 q11EdgeS003G031082P02LogH5_exact hBridge32
theorem q11EdgeS003G031082P02LogH3_exact : hsum (q11EdgeS003G031082P02LogY ^ 2) 3 3 = q11EdgeS003G031082P02LogH3 := by
  have hBridge1 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt2 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge6 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge8 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P02LogH3 = N3.frac (6901303750074658336507963639059566348343303432959) (48119912292633432402560973052797188770093399808613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P02LogH4 = N3.frac (2910541880554338273933044) (26087411624795779507992171) := rfl
  have hInt19 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26087411624795779507992171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6874273184661918914651567578971026967156199972659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1326732101151419227225 : Int) * (2910541880554338273933044 : Int) * (6874273184661918914651567578971026967156199972659 : Int) = (3861509344677060265199437155505625883871922900 : Int) * 263509208331270500080729 * 26087411624795779507992171 := rfl
  have hBridge23 : ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH4) = N3.frac (3861509344677060265199437155505625883871922900) (6874273184661918914651567578971026967156199972659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6874273184661918914651567578971026967156199972659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48119912292633432402560973052797188770093399808613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6874273184661918914651567578971026967156199972659 + (3861509344677060265199437155505625883871922900 : Int) * 7) * (48119912292633432402560973052797188770093399808613 : Int) = (6901303750074658336507963639059566348343303432959 : Int) * 7 * 6874273184661918914651567578971026967156199972659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH4)) = N3.frac (6901303750074658336507963639059566348343303432959) (48119912292633432402560973052797188770093399808613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48119912292633432402560973052797188770093399808613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48119912292633432402560973052797188770093399808613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6901303750074658336507963639059566348343303432959 : Int) * 48119912292633432402560973052797188770093399808613 = (6901303750074658336507963639059566348343303432959 : Int) * 48119912292633432402560973052797188770093399808613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH4)) = q11EdgeS003G031082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 3 2 q11EdgeS003G031082P02LogH4 q11EdgeS003G031082P02LogH3 q11EdgeS003G031082P02LogH4_exact hBridge32
theorem q11EdgeS003G031082P02LogH2_exact : hsum (q11EdgeS003G031082P02LogY ^ 2) 2 4 = q11EdgeS003G031082P02LogH2 := by
  have hBridge1 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt2 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge6 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge8 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P02LogH2 = N3.frac (12725820899327111017953543423553763805470657821612952886432409596525062752) (63400199966010037078709375245182542927734008928187265310120014448247594385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P02LogH3 = N3.frac (6901303750074658336507963639059566348343303432959) (48119912292633432402560973052797188770093399808613) := rfl
  have hInt19 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48119912292633432402560973052797188770093399808613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12680039993202007415741875049036508585546801785637453062024002889649518877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1326732101151419227225 : Int) * (6901303750074658336507963639059566348343303432959 : Int) * (12680039993202007415741875049036508585546801785637453062024002889649518877 : Int) = (9156181225020720442333674903451043984771207195099964881681341375108775 : Int) * 263509208331270500080729 * 48119912292633432402560973052797188770093399808613 := rfl
  have hBridge23 : ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH3) = N3.frac (9156181225020720442333674903451043984771207195099964881681341375108775) (12680039993202007415741875049036508585546801785637453062024002889649518877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12680039993202007415741875049036508585546801785637453062024002889649518877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63400199966010037078709375245182542927734008928187265310120014448247594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12680039993202007415741875049036508585546801785637453062024002889649518877 + (9156181225020720442333674903451043984771207195099964881681341375108775 : Int) * 5) * (63400199966010037078709375245182542927734008928187265310120014448247594385 : Int) = (12725820899327111017953543423553763805470657821612952886432409596525062752 : Int) * 5 * 12680039993202007415741875049036508585546801785637453062024002889649518877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH3)) = N3.frac (12725820899327111017953543423553763805470657821612952886432409596525062752) (63400199966010037078709375245182542927734008928187265310120014448247594385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63400199966010037078709375245182542927734008928187265310120014448247594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63400199966010037078709375245182542927734008928187265310120014448247594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12725820899327111017953543423553763805470657821612952886432409596525062752 : Int) * 63400199966010037078709375245182542927734008928187265310120014448247594385 = (12725820899327111017953543423553763805470657821612952886432409596525062752 : Int) * 63400199966010037078709375245182542927734008928187265310120014448247594385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH3)) = q11EdgeS003G031082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 2 3 q11EdgeS003G031082P02LogH3 q11EdgeS003G031082P02LogH2 q11EdgeS003G031082P02LogH3_exact hBridge32
theorem q11EdgeS003G031082P02LogH1_exact : hsum (q11EdgeS003G031082P02LogY ^ 2) 1 5 = q11EdgeS003G031082P02LogH1 := by
  have hBridge1 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt2 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge6 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge8 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P02LogH1 = N3.frac (1117145851092631362865344848090009710503884477814290747032898148873922342276849023007098664171751) (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P02LogH2 = N3.frac (12725820899327111017953543423553763805470657821612952886432409596525062752) (63400199966010037078709375245182542927734008928187265310120014448247594385) := rfl
  have hInt19 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63400199966010037078709375245182542927734008928187265310120014448247594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1326732101151419227225 : Int) * (12725820899327111017953543423553763805470657821612952886432409596525062752 : Int) * (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 : Int) = (3376751020128180290697923811911305317246966584837035685318304081520837490483660199850494364640 : Int) * 263509208331270500080729 * 63400199966010037078709375245182542927734008928187265310120014448247594385 := rfl
  have hBridge23 : ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH2) = N3.frac (3376751020128180290697923811911305317246966584837035685318304081520837490483660199850494364640) (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 + (3376751020128180290697923811911305317246966584837035685318304081520837490483660199850494364640 : Int) * 3) * (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 : Int) = (1117145851092631362865344848090009710503884477814290747032898148873922342276849023007098664171751 : Int) * 3 * 3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH2)) = N3.frac (1117145851092631362865344848090009710503884477814290747032898148873922342276849023007098664171751) (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1117145851092631362865344848090009710503884477814290747032898148873922342276849023007098664171751 : Int) * 3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 = (1117145851092631362865344848090009710503884477814290747032898148873922342276849023007098664171751 : Int) * 3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH2)) = q11EdgeS003G031082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 1 4 q11EdgeS003G031082P02LogH2 q11EdgeS003G031082P02LogH1 q11EdgeS003G031082P02LogH2_exact hBridge32
theorem q11EdgeS003G031082P02LogH0_exact : hsum (q11EdgeS003G031082P02LogY ^ 2) 0 6 = q11EdgeS003G031082P02LogH0 := by
  have hBridge1 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt2 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge6 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge8 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P02LogH0 = N3.frac (881947394734123426234761622870268951054749380867292270701357677880210686918464513153620377429877591519219773408669912732) (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P02LogH1 = N3.frac (1117145851092631362865344848090009710503884477814290747032898148873922342276849023007098664171751) (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333) := rfl
  have hInt19 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1326732101151419227225 : Int) * (1117145851092631362865344848090009710503884477814290747032898148873922342276849023007098664171751 : Int) * (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 : Int) = (1482153262312717315142893513252853498958144709519086003627129039151699172634427352976227774702611754497067331095120975 : Int) * 263509208331270500080729 * 3341307300217509547723940772834295215559912533688361134042739534377204514359096088421744509421333 := rfl
  have hBridge23 : ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH1) = N3.frac (1482153262312717315142893513252853498958144709519086003627129039151699172634427352976227774702611754497067331095120975) (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 + (1482153262312717315142893513252853498958144709519086003627129039151699172634427352976227774702611754497067331095120975 : Int) * 1) * (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 : Int) = (881947394734123426234761622870268951054749380867292270701357677880210686918464513153620377429877591519219773408669912732 : Int) * 1 * 880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH1)) = N3.frac (881947394734123426234761622870268951054749380867292270701357677880210686918464513153620377429877591519219773408669912732) (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (881947394734123426234761622870268951054749380867292270701357677880210686918464513153620377429877591519219773408669912732 : Int) * 880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 = (881947394734123426234761622870268951054749380867292270701357677880210686918464513153620377429877591519219773408669912732 : Int) * 880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P02LogY ^ 2) * q11EdgeS003G031082P02LogH1)) = q11EdgeS003G031082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 0 5 q11EdgeS003G031082P02LogH1 q11EdgeS003G031082P02LogH0 q11EdgeS003G031082P02LogH1_exact hBridge32
theorem q11EdgeS003G031082P02LogP0_exact : (q11EdgeS003G031082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P02LogP0 := by
  have hBridge1 : q11EdgeS003G031082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082P02LogP1_exact : (q11EdgeS003G031082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P02LogP1 := by
  have hBridge1 : q11EdgeS003G031082P02LogP1 = N3.frac (1326732101151419227225) (263509208331270500080729) := rfl
  have hBridge2 : q11EdgeS003G031082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt4 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge8 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge10 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1326732101151419227225 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 1 * 263509208331270500080729 := rfl
  have hBridge15 : (q11EdgeS003G031082P02LogP0 * (q11EdgeS003G031082P02LogY ^ 2)) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326732101151419227225 : Int) * 263509208331270500080729 = (1326732101151419227225 : Int) * 263509208331270500080729 := rfl
  have hBridge19 : (q11EdgeS003G031082P02LogP0 * (q11EdgeS003G031082P02LogY ^ 2)) = q11EdgeS003G031082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 0 q11EdgeS003G031082P02LogP0 q11EdgeS003G031082P02LogP1 q11EdgeS003G031082P02LogP0_exact hBridge19
theorem q11EdgeS003G031082P02LogP2_exact : (q11EdgeS003G031082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P02LogP2 := by
  have hBridge1 : q11EdgeS003G031082P02LogP2 = N3.frac (1760218068225659699958969081823416181200625) (69437102875372918329813813929000272395517171441) := rfl
  have hBridge2 : q11EdgeS003G031082P02LogP1 = N3.frac (1326732101151419227225) (263509208331270500080729) := rfl
  have hBridge3 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt4 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge8 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge10 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge9.trans hBridge8
  have hInt11 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69437102875372918329813813929000272395517171441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1326732101151419227225 : Int) * (1326732101151419227225 : Int) * (69437102875372918329813813929000272395517171441 : Int) = (1760218068225659699958969081823416181200625 : Int) * 263509208331270500080729 * 263509208331270500080729 := rfl
  have hBridge15 : (q11EdgeS003G031082P02LogP1 * (q11EdgeS003G031082P02LogY ^ 2)) = N3.frac (1760218068225659699958969081823416181200625) (69437102875372918329813813929000272395517171441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69437102875372918329813813929000272395517171441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69437102875372918329813813929000272395517171441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1760218068225659699958969081823416181200625 : Int) * 69437102875372918329813813929000272395517171441 = (1760218068225659699958969081823416181200625 : Int) * 69437102875372918329813813929000272395517171441 := rfl
  have hBridge19 : (q11EdgeS003G031082P02LogP1 * (q11EdgeS003G031082P02LogY ^ 2)) = q11EdgeS003G031082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 1 q11EdgeS003G031082P02LogP1 q11EdgeS003G031082P02LogP2 q11EdgeS003G031082P02LogP1_exact hBridge19
theorem q11EdgeS003G031082P02LogP3_exact : (q11EdgeS003G031082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P02LogP3 := by
  have hBridge1 : q11EdgeS003G031082P02LogP3 = N3.frac (2335337816141721695475804382405234323659071380830084210187015625) (18297316007506504207419733115492797381741416718091562860063496233260489) := rfl
  have hBridge2 : q11EdgeS003G031082P02LogP2 = N3.frac (1760218068225659699958969081823416181200625) (69437102875372918329813813929000272395517171441) := rfl
  have hBridge3 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt4 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge8 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge10 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge9.trans hBridge8
  have hInt11 : (69437102875372918329813813929000272395517171441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18297316007506504207419733115492797381741416718091562860063496233260489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1760218068225659699958969081823416181200625 : Int) * (1326732101151419227225 : Int) * (18297316007506504207419733115492797381741416718091562860063496233260489 : Int) = (2335337816141721695475804382405234323659071380830084210187015625 : Int) * 69437102875372918329813813929000272395517171441 * 263509208331270500080729 := rfl
  have hBridge15 : (q11EdgeS003G031082P02LogP2 * (q11EdgeS003G031082P02LogY ^ 2)) = N3.frac (2335337816141721695475804382405234323659071380830084210187015625) (18297316007506504207419733115492797381741416718091562860063496233260489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18297316007506504207419733115492797381741416718091562860063496233260489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18297316007506504207419733115492797381741416718091562860063496233260489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2335337816141721695475804382405234323659071380830084210187015625 : Int) * 18297316007506504207419733115492797381741416718091562860063496233260489 = (2335337816141721695475804382405234323659071380830084210187015625 : Int) * 18297316007506504207419733115492797381741416718091562860063496233260489 := rfl
  have hBridge19 : (q11EdgeS003G031082P02LogP2 * (q11EdgeS003G031082P02LogY ^ 2)) = q11EdgeS003G031082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 2 q11EdgeS003G031082P02LogP2 q11EdgeS003G031082P02LogP3 q11EdgeS003G031082P02LogP2_exact hBridge19
theorem q11EdgeS003G031082P02LogP4_exact : (q11EdgeS003G031082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P02LogP4 := by
  have hBridge1 : q11EdgeS003G031082P02LogP4 = N3.frac (3098367647708073186225394773143467045894582748881170871034749873214270503666500390625) (4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481) := rfl
  have hBridge2 : q11EdgeS003G031082P02LogP3 = N3.frac (2335337816141721695475804382405234323659071380830084210187015625) (18297316007506504207419733115492797381741416718091562860063496233260489) := rfl
  have hBridge3 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt4 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge8 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge10 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge9.trans hBridge8
  have hInt11 : (18297316007506504207419733115492797381741416718091562860063496233260489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2335337816141721695475804382405234323659071380830084210187015625 : Int) * (1326732101151419227225 : Int) * (4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481 : Int) = (3098367647708073186225394773143467045894582748881170871034749873214270503666500390625 : Int) * 18297316007506504207419733115492797381741416718091562860063496233260489 * 263509208331270500080729 := rfl
  have hBridge15 : (q11EdgeS003G031082P02LogP3 * (q11EdgeS003G031082P02LogY ^ 2)) = N3.frac (3098367647708073186225394773143467045894582748881170871034749873214270503666500390625) (4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3098367647708073186225394773143467045894582748881170871034749873214270503666500390625 : Int) * 4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481 = (3098367647708073186225394773143467045894582748881170871034749873214270503666500390625 : Int) * 4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481 := rfl
  have hBridge19 : (q11EdgeS003G031082P02LogP3 * (q11EdgeS003G031082P02LogY ^ 2)) = q11EdgeS003G031082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 3 q11EdgeS003G031082P02LogP3 q11EdgeS003G031082P02LogP4 q11EdgeS003G031082P02LogP3_exact hBridge19
theorem q11EdgeS003G031082P02LogP5_exact : (q11EdgeS003G031082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P02LogP5 := by
  have hBridge1 : q11EdgeS003G031082P02LogP5 = N3.frac (4110703819383312207897479751179043199443921159088082557717336869944314690435055833078519971393598134765625) (1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649) := rfl
  have hBridge2 : q11EdgeS003G031082P02LogP4 = N3.frac (3098367647708073186225394773143467045894582748881170871034749873214270503666500390625) (4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481) := rfl
  have hBridge3 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt4 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge8 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge10 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge9.trans hBridge8
  have hInt11 : (4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3098367647708073186225394773143467045894582748881170871034749873214270503666500390625 : Int) * (1326732101151419227225 : Int) * (1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649 : Int) = (4110703819383312207897479751179043199443921159088082557717336869944314690435055833078519971393598134765625 : Int) * 4821511255725122002487649022848910844963798749911055027478700626806932921153096808689386016481 * 263509208331270500080729 := rfl
  have hBridge15 : (q11EdgeS003G031082P02LogP4 * (q11EdgeS003G031082P02LogY ^ 2)) = N3.frac (4110703819383312207897479751179043199443921159088082557717336869944314690435055833078519971393598134765625) (1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4110703819383312207897479751179043199443921159088082557717336869944314690435055833078519971393598134765625 : Int) * 1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649 = (4110703819383312207897479751179043199443921159088082557717336869944314690435055833078519971393598134765625 : Int) * 1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649 := rfl
  have hBridge19 : (q11EdgeS003G031082P02LogP4 * (q11EdgeS003G031082P02LogY ^ 2)) = q11EdgeS003G031082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 4 q11EdgeS003G031082P02LogP4 q11EdgeS003G031082P02LogP5 q11EdgeS003G031082P02LogP4_exact hBridge19
theorem q11EdgeS003G031082P02LogP6_exact : (q11EdgeS003G031082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P02LogP6 := by
  have hBridge1 : q11EdgeS003G031082P02LogP6 = N3.frac (5453802715501585925604649213467474137116611554949977107494719856182544991078034688680461352911966438102426534706537343994140625) (334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121) := rfl
  have hBridge2 : q11EdgeS003G031082P02LogP5 = N3.frac (4110703819383312207897479751179043199443921159088082557717336869944314690435055833078519971393598134765625) (1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649) := rfl
  have hBridge3 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hInt4 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge8 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge10 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge9.trans hBridge8
  have hInt11 : (1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4110703819383312207897479751179043199443921159088082557717336869944314690435055833078519971393598134765625 : Int) * (1326732101151419227225 : Int) * (334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121 : Int) = (5453802715501585925604649213467474137116611554949977107494719856182544991078034688680461352911966438102426534706537343994140625 : Int) * 1270512613956436809407819234281408510181516935292601998120823302800950920268153081963411471363888859689354554224494649 * 263509208331270500080729 := rfl
  have hBridge15 : (q11EdgeS003G031082P02LogP5 * (q11EdgeS003G031082P02LogY ^ 2)) = N3.frac (5453802715501585925604649213467474137116611554949977107494719856182544991078034688680461352911966438102426534706537343994140625) (334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5453802715501585925604649213467474137116611554949977107494719856182544991078034688680461352911966438102426534706537343994140625 : Int) * 334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121 = (5453802715501585925604649213467474137116611554949977107494719856182544991078034688680461352911966438102426534706537343994140625 : Int) * 334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121 := rfl
  have hBridge19 : (q11EdgeS003G031082P02LogP5 * (q11EdgeS003G031082P02LogY ^ 2)) = q11EdgeS003G031082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02LogY ^ 2) 5 q11EdgeS003G031082P02LogP5 q11EdgeS003G031082P02LogP6 q11EdgeS003G031082P02LogP5_exact hBridge19
def q11EdgeS003G031082P02LogPositive : QI := ⟨((683974279009 : Rat) / 549755813888), ((341987139505 : Rat) / 274877906944)⟩
theorem q11EdgeS003G031082P02LogPositive_exact : logPos q11EdgeS003G031082P02LogArgument q11EdgeS003G031082P02LogK = q11EdgeS003G031082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082P02LogArgument q11EdgeS003G031082P02LogK q11EdgeS003G031082P02LogDown q11EdgeS003G031082P02LogUp q11EdgeS003G031082P02LogY q11EdgeS003G031082P02LogH0 q11EdgeS003G031082P02LogP6 q11EdgeS003G031082P02LogPositive
    q11EdgeS003G031082P02LogDown_exact q11EdgeS003G031082P02LogUp_exact q11EdgeS003G031082P02LogY_exact q11EdgeS003G031082P02LogH0_exact q11EdgeS003G031082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P02LogDown = N3.frac (238453573029) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G031082P02LogUp = N3.frac (953814292117) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P02LogY = N3.frac (-36424333915) (513331479973) := rfl
  have hBridge7 : q11EdgeS003G031082P02LogH0 = N3.frac (881947394734123426234761622870268951054749380867292270701357677880210686918464513153620377429877591519219773408669912732) (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757) := rfl
  have hBridge8 : q11EdgeS003G031082P02LogP6 = N3.frac (5453802715501585925604649213467474137116611554949977107494719856182544991078034688680461352911966438102426534706537343994140625) (334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (238453573029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238453573028 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (513331479973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513331479972 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-36424333915 : Int) * 1 < (0 : Int) * 513331479973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36424333914 rfl
  have hBridge16 : q11EdgeS003G031082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G031082P02LogY) = N3.frac (36424333915) (513331479973) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-36424333915) (513331479973))
  have hInt18 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-36424333915 : Int) * (881947394734123426234761622870268951054749380867292270701357677880210686918464513153620377429877591519219773408669912732 : Int) * (451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561 : Int) = (-32124346401260024321998828531853976999074982895349765969924823302957803430869673806185378318654190891072033166908030657364277905780 : Int) * 513331479973 * 880465241471810708919618729357016097555791236157773184697730548841058987745830085800644149655174979764722706077574791757 := rfl
  have hBridge22 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0) = N3.frac (-32124346401260024321998828531853976999074982895349765969924823302957803430869673806185378318654190891072033166908030657364277905780) (451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32124346401260024321998828531853976999074982895349765969924823302957803430869673806185378318654190891072033166908030657364277905780 : Int) * (451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561 : Int) = (-64248692802520048643997657063707953998149965790699531939849646605915606861739347612370756637308381782144066333816061314728555811560 : Int) * 1 * 451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0)) = N3.frac (-64248692802520048643997657063707953998149965790699531939849646605915606861739347612370756637308381782144066333816061314728555811560) (451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171859156357198779562351984344213884143040451456548186897985579961619086079396416992705142275952538376674854492893611471395745991998803423840910559063733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36424333915 : Int) * (5453802715501585925604649213467474137116611554949977107494719856182544991078034688680461352911966438102426534706537343994140625 : Int) * (171859156357198779562351984344213884143040451456548186897985579961619086079396416992705142275952538376674854492893611471395745991998803423840910559063733 : Int) = (198651131215963512466288091227781392961961954570845337284993525140973795949537031322450195054718123140715963071907252751059797928466796875 : Int) * 513331479973 * 334791773078553759133324408315682574479094640693930834315327227716743421283550522495446814178101063195040333780347350767315350429543728519121 := rfl
  have hBridge32 : ((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) = N3.frac (198651131215963512466288091227781392961961954570845337284993525140973795949537031322450195054718123140715963071907252751059797928466796875) (171859156357198779562351984344213884143040451456548186897985579961619086079396416992705142275952538376674854492893611471395745991998803423840910559063733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (513331479973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-36424333915 : Int) * (-36424333915 : Int) * (263509208331270500080729 : Int) = (1326732101151419227225 : Int) * 513331479973 * 513331479973 := rfl
  have hBridge37 : (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) = N3.frac (1326732101151419227225) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G031082P02LogY ^ 2) = (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogY) := pow_two q11EdgeS003G031082P02LogY
  have hBridge39 : (q11EdgeS003G031082P02LogY ^ 2) = N3.frac (1326732101151419227225) (263509208331270500080729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 263509208331270500080729 - (1326732101151419227225 : Int) * 1) * (263509208331270500080729 : Int) = (262182476230119080853504 : Int) * 1 * 263509208331270500080729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2)) = N3.frac (262182476230119080853504) (263509208331270500080729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (171859156357198779562351984344213884143040451456548186897985579961619086079396416992705142275952538376674854492893611471395745991998803423840910559063733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (263509208331270500080729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (170993869481420030275237794831542817685588342681039369655547790836439022898055608325777893655946202782981678044114742164366182975446612028903709797777408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (262182476230119080853504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (198651131215963512466288091227781392961961954570845337284993525140973795949537031322450195054718123140715963071907252751059797928466796875 : Int) * 263509208331270500080729 * (170993869481420030275237794831542817685588342681039369655547790836439022898055608325777893655946202782981678044114742164366182975446612028903709797777408 : Int) = (198651131215963512466288091227781392961961954570845337284993525140973795949537031322450195054718123140715963071907252751059797928466796875 : Int) * 171859156357198779562351984344213884143040451456548186897985579961619086079396416992705142275952538376674854492893611471395745991998803423840910559063733 * (262182476230119080853504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2))) = N3.frac (198651131215963512466288091227781392961961954570845337284993525140973795949537031322450195054718123140715963071907252751059797928466796875) (170993869481420030275237794831542817685588342681039369655547790836439022898055608325777893655946202782981678044114742164366182975446612028903709797777408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (170993869481420030275237794831542817685588342681039369655547790836439022898055608325777893655946202782981678044114742164366182975446612028903709797777408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (85496934740710015137618897415771408842794171340519684827773895418219511449027804162888946827973101391490839022057371082183091487723306014451854898888704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (198651131215963512466288091227781392961961954570845337284993525140973795949537031322450195054718123140715963071907252751059797928466796875 : Int) * (85496934740710015137618897415771408842794171340519684827773895418219511449027804162888946827973101391490839022057371082183091487723306014451854898888704 : Int) = (198651131215963512466288091227781392961961954570845337284993525140973795949537031322450195054718123140715963071907252751059797928466796875 : Int) * 1 * 170993869481420030275237794831542817685588342681039369655547790836439022898055608325777893655946202782981678044114742164366182975446612028903709797777408 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2)))) = N3.frac (198651131215963512466288091227781392961961954570845337284993525140973795949537031322450195054718123140715963071907252751059797928466796875) (85496934740710015137618897415771408842794171340519684827773895418219511449027804162888946827973101391490839022057371082183091487723306014451854898888704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G031082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G031082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G031082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G031082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((953814292117 : Int) * 274877906944 - (238453573029 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G031082P02LogUp - q11EdgeS003G031082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (953814292116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (238453573029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (953814292116 : Int) = (1 : Int) * 1099511627776 * (238453573029 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G031082P02LogUp - q11EdgeS003G031082P02LogDown) / q11EdgeS003G031082P02LogDown) = N3.frac (1) (953814292116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (85496934740710015137618897415771408842794171340519684827773895418219511449027804162888946827973101391490839022057371082183091487723306014451854898888704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-64248692802520048643997657063707953998149965790699531939849646605915606861739347612370756637308381782144066333816061314728555811560 : Int) * 85496934740710015137618897415771408842794171340519684827773895418219511449027804162888946827973101391490839022057371082183091487723306014451854898888704 - (198651131215963512466288091227781392961961954570845337284993525140973795949537031322450195054718123140715963071907252751059797928466796875 : Int) * 451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561) * (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 : Int) = (-401068604131266925174920599281528079974429790775503136531527044170368009027312190445661410827840326380865678675995632694570947742323154783115493313575595 : Int) * 451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561 * 85496934740710015137618897415771408842794171340519684827773895418219511449027804162888946827973101391490839022057371082183091487723306014451854898888704 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2))))) = N3.frac (-401068604131266925174920599281528079974429790775503136531527044170368009027312190445661410827840326380865678675995632694570947742323154783115493313575595) (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G031082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-401068604131266925174920599281528079974429790775503136531527044170368009027312190445661410827840326380865678675995632694570947742323154783115493313575595 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232) * (1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000 : Int) = (1673803666669571368938639004841598690203119789112488431690503677237613028833407074814470576943040947163771906328477745813607855680205218841397718850895380614532381204569 : Int) * 2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2))))) + ((q11EdgeS003G031082P02LogK : Rat) * L2.lo)) = N3.frac (1673803666669571368938639004841598690203119789112488431690503677237613028833407074814470576943040947163771906328477745813607855680205218841397718850895380614532381204569) (1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (85496934740710015137618897415771408842794171340519684827773895418219511449027804162888946827973101391490839022057371082183091487723306014451854898888704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-64248692802520048643997657063707953998149965790699531939849646605915606861739347612370756637308381782144066333816061314728555811560 : Int) * 85496934740710015137618897415771408842794171340519684827773895418219511449027804162888946827973101391490839022057371082183091487723306014451854898888704 + (198651131215963512466288091227781392961961954570845337284993525140973795949537031322450195054718123140715963071907252751059797928466796875 : Int) * 451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561) * (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 : Int) = (-401068604131253814200260345689705304960408757203567647042525368378107199454652886175128741383773044667992067279868345441008201863641584836452214504981845 : Int) * 451970525469509407969818194235726816049499263193892859028939499290954370128160229103434233979215069980905434046758949599218090982561 * 85496934740710015137618897415771408842794171340519684827773895418219511449027804162888946827973101391490839022057371082183091487723306014451854898888704 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2))))) = N3.frac (-401068604131253814200260345689705304960408757203567647042525368378107199454652886175128741383773044667992067279868345441008201863641584836452214504981845) (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (953814292116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-401068604131253814200260345689705304960408757203567647042525368378107199454652886175128741383773044667992067279868345441008201863641584836452214504981845 : Int) * 953814292116 + (1 : Int) * 2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232) * (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 : Int) = (-401068604128295797246892760238437204542415275466847178848096619674934272266817055000532585174025056193740576736145160399180370056671750157683982883915093 : Int) * 2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 * 953814292116 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2))))) + ((q11EdgeS003G031082P02LogUp - q11EdgeS003G031082P02LogDown) / q11EdgeS003G031082P02LogDown)) = N3.frac (-401068604128295797246892760238437204542415275466847178848096619674934272266817055000532585174025056193740576736145160399180370056671750157683982883915093) (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G031082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-401068604128295797246892760238437204542415275466847178848096619674934272266817055000532585174025056193740576736145160399180370056671750157683982883915093 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232) * (1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000 : Int) = (1673803666670988113139188434132359558481192795999016861993626598134099328328688395645164448159553200573098351159609059608329923065453017339959384608956904145947282186151 : Int) * 2821398846443430499541423614720456491812207654237149599316538548801243877817917537375335245323112345919197687727893245712042019094869098476911211663327232 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2))))) + ((q11EdgeS003G031082P02LogUp - q11EdgeS003G031082P02LogDown) / q11EdgeS003G031082P02LogDown)) + ((q11EdgeS003G031082P02LogK : Rat) * L2.hi)) = N3.frac (1673803666670988113139188434132359558481192795999016861993626598134099328328688395645164448159553200573098351159609059608329923065453017339959384608956904145947282186151) (1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1367948558018 : Int) * 1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000 ≤ (1673803666669571368938639004841598690203119789112488431690503677237613028833407074814470576943040947163771906328477745813607855680205218841397718850895380614532381204569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162036342401523231279206511093344478236671962819478606031570862052072846395583173316779854307481529484490135890612151905086901351155817347572431075573659297008838508544 rfl
  have hInt115 : (1673803666669571368938639004841598690203119789112488431690503677237613028833407074814470576943040947163771906328477745813607855680205218841397718850895380614532381204569 : Int) * 1099511627776 < ((1367948558018 : Int)+1) * 1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183311465694137216576468048843396631521804129632165146694287134316928483893264529365398283148989124964590182430564971027367216945881831080825325340426340702991161491455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2))))) + ((q11EdgeS003G031082P02LogK : Rat) * L2.lo))) = N3.frac (1367948558018) 1099511627776 := root129_rdn_cert (1367948558018 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1367948558020 : Int)-1) * 1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000 < (1673803666670988113139188434132359558481192795999016861993626598134099328328688395645164448159553200573098351159609059608329923065453017339959384608956904145947282186151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374415256394173576455827429143777378851927998656682704417049222622483813710250315448902792389335851075662087609738857234399799328104081279441407040099309978093854130175 rfl
  have hInt119 : (1673803666670988113139188434132359558481192795999016861993626598134099328328688395645164448159553200573098351159609059608329923065453017339959384608956904145947282186151 : Int) * 1099511627776 ≤ (1367948558020 : Int) * 1345347808095660447855674559936741109758476092451643752725857996369001330288847702682178137456470654449080318321177122932454118297037648428397756416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 970932551701486871399847130792963730906548093794961048308808773746517516578597387233275345067134803373418230711438265698054318968933567148956349375900690021906145869824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2))))) + ((q11EdgeS003G031082P02LogUp - q11EdgeS003G031082P02LogDown) / q11EdgeS003G031082P02LogDown)) + ((q11EdgeS003G031082P02LogK : Rat) * L2.hi))) = N3.frac (1367948558020) 1099511627776 := root129_rup_cert (1367948558020 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G031082P02LogPositive.lo = N3.frac (683974279009) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G031082P02LogPositive.hi = N3.frac (341987139505) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1367948558018 : Int) * 549755813888 = (683974279009 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2))))) + ((q11EdgeS003G031082P02LogK : Rat) * L2.lo))) = q11EdgeS003G031082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1367948558020 : Int) * 274877906944 = (341987139505 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G031082P02LogY * q11EdgeS003G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P02LogY) * q11EdgeS003G031082P02LogP6) / ((1 : Rat) - (q11EdgeS003G031082P02LogY ^ 2))))) + ((q11EdgeS003G031082P02LogUp - q11EdgeS003G031082P02LogDown) / q11EdgeS003G031082P02LogDown)) + ((q11EdgeS003G031082P02LogK : Rat) * L2.hi))) = q11EdgeS003G031082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G031082P02LogValue : QI := ⟨((683974279009 : Rat) / 549755813888), ((341987139505 : Rat) / 274877906944)⟩
theorem q11EdgeS003G031082P02LogValue_exact : logI q11EdgeS003G031082P02LogArgument = q11EdgeS003G031082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082P02LogArgument q11EdgeS003G031082P02LogK q11EdgeS003G031082P02LogPositive q11EdgeS003G031082P02LogValue q11EdgeS003G031082P02LogK_exact q11EdgeS003G031082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P02LogArgument = N3.frac (5845163078631929739753952113680112455158841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (5845163078631929739753952113680112455158841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5845163078631929739753952113680112455158840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P02LogPositive.lo = N3.frac (683974279009) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G031082P02LogPositive.hi = N3.frac (341987139505) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G031082P02LogValue.lo = N3.frac (683974279009) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G031082P02LogValue.hi = N3.frac (341987139505) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (683974279009 : Int) * 549755813888 = (683974279009 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G031082P02LogPositive.lo = q11EdgeS003G031082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (341987139505 : Int) * 274877906944 = (341987139505 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G031082P02LogPositive.hi = q11EdgeS003G031082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082P02AtanMagnitude : Rat := ((2351864963620724955221 : Rat) / 560262680825000000000)
def q11EdgeS003G031082P02AtanReduced : Rat := ((560262680825000000000 : Rat) / 2351864963620724955221)
def q11EdgeS003G031082P02AtanRatio : Rat := ((-110814240320724955221 : Rat) / 9967722535307899820884)
def q11EdgeS003G031082P02AtanDown : Rat := ((-1527951161 : Rat) / 137438953472)
def q11EdgeS003G031082P02AtanUp : Rat := ((-12223609287 : Rat) / 1099511627776)
def q11EdgeS003G031082P02AtanIndex : Nat := 1
theorem q11EdgeS003G031082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082P02AtanArgument = q11EdgeS003G031082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082P02AtanArgument = N3.frac (2351864963620724955221) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (2351864963620724955221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2351864963620724955221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082P02AtanMagnitude = N3.frac (2351864963620724955221) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2351864963620724955221 : Int) * 560262680825000000000 = (2351864963620724955221 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082P02AtanArgument = q11EdgeS003G031082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082P02AtanMagnitude = q11EdgeS003G031082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G031082P02AtanMagnitude = N3.frac (2351864963620724955221) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (1 : Int) * 560262680825000000000 < (2351864963620724955221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1791602282795724955220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2351864963620724955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2351864963620724955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 560262680825000000000 * (2351864963620724955221 : Int) = (560262680825000000000 : Int) * 1 * (2351864963620724955221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082P02AtanMagnitude) = N3.frac (560262680825000000000) (2351864963620724955221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082P02AtanReduced = N3.frac (560262680825000000000) (2351864963620724955221) := rfl
  have hInt14 : (2351864963620724955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2351864963620724955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560262680825000000000 : Int) * 2351864963620724955221 = (560262680825000000000 : Int) * 2351864963620724955221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082P02AtanMagnitude) = q11EdgeS003G031082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082P02AtanIndex_exact : atIdx q11EdgeS003G031082P02AtanReduced = q11EdgeS003G031082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G031082P02AtanReduced = N3.frac (560262680825000000000) (2351864963620724955221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2351864963620724955221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2351864963620724955220 rfl
  have hInt12 : (1 : Int) * 2351864963620724955221 ≤ (560262680825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2130236482979275044779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2351864963620724955221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2351864963620724955220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (560262680825000000000 : Int) * 8 < (3 : Int) * 2351864963620724955221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2573493444262174865662 rfl
  have hBridge25 : q11EdgeS003G031082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G031082P02AtanIndex]
theorem q11EdgeS003G031082P02AtanRatio_exact : (q11EdgeS003G031082P02AtanReduced - (q11EdgeS003G031082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082P02AtanReduced * ((q11EdgeS003G031082P02AtanIndex : Rat) / 4)) = q11EdgeS003G031082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G031082P02AtanReduced = N3.frac (560262680825000000000) (2351864963620724955221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G031082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G031082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2351864963620724955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9407459854482899820884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((560262680825000000000 : Int) * 4 - (1 : Int) * 2351864963620724955221) * (9407459854482899820884 : Int) = (-110814240320724955221 : Int) * 2351864963620724955221 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082P02AtanReduced - ((q11EdgeS003G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-110814240320724955221) (9407459854482899820884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2351864963620724955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2351864963620724955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560262680825000000000 : Int) * (1 : Int) * (2351864963620724955221 : Int) = (140065670206250000000 : Int) * 2351864963620724955221 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082P02AtanReduced * ((q11EdgeS003G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (140065670206250000000) (2351864963620724955221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2351864963620724955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2351864963620724955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2351864963620724955221 + (140065670206250000000 : Int) * 1) * (2351864963620724955221 : Int) = (2491930633826974955221 : Int) * 1 * 2351864963620724955221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082P02AtanReduced * ((q11EdgeS003G031082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2491930633826974955221) (2351864963620724955221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9407459854482899820884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2351864963620724955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9967722535307899820884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2491930633826974955221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-110814240320724955221 : Int) * 2351864963620724955221 * (9967722535307899820884 : Int) = (-110814240320724955221 : Int) * 9407459854482899820884 * (2491930633826974955221 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P02AtanReduced - ((q11EdgeS003G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P02AtanReduced * ((q11EdgeS003G031082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-110814240320724955221) (9967722535307899820884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082P02AtanRatio = N3.frac (-110814240320724955221) (9967722535307899820884) := rfl
  have hInt35 : (9967722535307899820884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9967722535307899820884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-110814240320724955221 : Int) * 9967722535307899820884 = (-110814240320724955221 : Int) * 9967722535307899820884 := rfl
  have hBridge38 : ((q11EdgeS003G031082P02AtanReduced - ((q11EdgeS003G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P02AtanReduced * ((q11EdgeS003G031082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082P02AtanDown_exact : rdn q11EdgeS003G031082P02AtanRatio = q11EdgeS003G031082P02AtanDown := by
  have hBridge1 : q11EdgeS003G031082P02AtanRatio = N3.frac (-110814240320724955221) (9967722535307899820884) := rfl
  have hInt2 : 0 < (9967722535307899820884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-12223609288 : Int) * 9967722535307899820884 ≤ (-110814240320724955221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6995404366904778952096 rfl
  have hInt4 : (-110814240320724955221 : Int) * 1099511627776 < ((-12223609288 : Int)+1) * 9967722535307899820884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2972318168403120868787 rfl
  have hBridge5 : (rdn q11EdgeS003G031082P02AtanRatio) = N3.frac (-12223609288) 1099511627776 := root129_rdn_cert (-12223609288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12223609288 : Int) * 137438953472 = (-1527951161 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082P02AtanRatio) = q11EdgeS003G031082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082P02AtanUp_exact : rup q11EdgeS003G031082P02AtanRatio = q11EdgeS003G031082P02AtanUp := by
  have hBridge1 : q11EdgeS003G031082P02AtanRatio = N3.frac (-110814240320724955221) (9967722535307899820884) := rfl
  have hInt2 : 0 < (9967722535307899820884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-12223609287 : Int)-1) * 9967722535307899820884 < (-110814240320724955221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6995404366904778952095 rfl
  have hInt4 : (-110814240320724955221 : Int) * 1099511627776 ≤ (-12223609287 : Int) * 9967722535307899820884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2972318168403120868788 rfl
  have hBridge5 : (rup q11EdgeS003G031082P02AtanRatio) = N3.frac (-12223609287) 1099511627776 := root129_rup_cert (-12223609287 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P02AtanUp = N3.frac (-12223609287) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12223609287 : Int) * 1099511627776 = (-12223609287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082P02AtanRatio) = q11EdgeS003G031082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082P02AtanH0 : Rat := ((757514688302924095765938646111904841041538329688837412543199709448316628599133532370628191757194443010960975597567 : Rat) / (315 * 2 ^ 370))
def q11EdgeS003G031082P02AtanH1 : Rat := ((13367057351556477140595712411529235763835557039184432552550954711626196778730371864787287633 : Rat) / (315 * 2 ^ 296))
def q11EdgeS003G031082P02AtanH2 : Rat := ((424581677462582969599790582002814740781308432673435673159153793178207 : Rat) / (315 * 2 ^ 222))
def q11EdgeS003G031082P02AtanH3 : Rat := ((3210998639779959890700498973246887226638106109 : Rat) / (63 * 2 ^ 148))
def q11EdgeS003G031082P02AtanH4 : Rat := ((18887555775773707106485 : Rat) / (9 * 2 ^ 74))
def q11EdgeS003G031082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P02AtanP1 : Rat := ((2334634750401247921 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G031082P02AtanP2 : Rat := ((5450519417781097179624709394106822241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G031082P02AtanP3 : Rat := ((12724972040488526953433634186556610620526006826117810961 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G031082P02AtanP4 : Rat := ((29708161923608790577826943455140755525729444975284429228893074899172262081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G031082P02AtanP5 : Rat := ((69357707197404266097046749713334123750782266254580121416506250305725288725000069530868383601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G031082P02AtanP6 : Rat := ((161924913431214745246697412623273176231659281615053204576513446002245091029846242577212544655341118994531743521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G031082P02AtanH6_exact : hsum (-q11EdgeS003G031082P02AtanDown ^ 2) 6 0 = q11EdgeS003G031082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge8 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (-2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082P02AtanH5_exact : hsum (-q11EdgeS003G031082P02AtanDown ^ 2) 5 1 = q11EdgeS003G031082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge8 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (-2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2334634750401247921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH6)) = q11EdgeS003G031082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P02AtanDown ^ 2) 5 0 q11EdgeS003G031082P02AtanH6 q11EdgeS003G031082P02AtanH5 q11EdgeS003G031082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_99aeef1a6a7b4647 : q11EdgeS003G031082P02AtanH4 = N3.frac (18887555775773707106485) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanH4_exact : hsum (-q11EdgeS003G031082P02AtanDown ^ 2) 4 2 = q11EdgeS003G031082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge8 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (-2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P02AtanH4 = N3.frac (18887555775773707106485) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_99aeef1a6a7b4647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2334634750401247921 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-212239522763749811 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH5) = N3.frac (-212239522763749811) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-212239522763749811 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18887555775773707106485 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH5)) = N3.frac (18887555775773707106485) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18887555775773707106485 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18887555775773707106485 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH5)) = q11EdgeS003G031082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P02AtanDown ^ 2) 4 1 q11EdgeS003G031082P02AtanH5 q11EdgeS003G031082P02AtanH4 q11EdgeS003G031082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_407ba69ae75c0ad2 : q11EdgeS003G031082P02AtanH3 = N3.frac (3210998639779959890700498973246887226638106109) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanH3_exact : hsum (-q11EdgeS003G031082P02AtanDown ^ 2) 3 3 = q11EdgeS003G031082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge8 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (-2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P02AtanH3 = N3.frac (3210998639779959890700498973246887226638106109) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_407ba69ae75c0ad2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P02AtanH4 = N3.frac (18887555775773707106485) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_99aeef1a6a7b4647
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2334634750401247921 : Int) * (18887555775773707106485 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-44095544064263097234922573496690031867685 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH4) = N3.frac (-44095544064263097234922573496690031867685) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-44095544064263097234922573496690031867685 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3210998639779959890700498973246887226638106109 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH4)) = N3.frac (3210998639779959890700498973246887226638106109) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3210998639779959890700498973246887226638106109 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3210998639779959890700498973246887226638106109 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH4)) = q11EdgeS003G031082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P02AtanDown ^ 2) 3 2 q11EdgeS003G031082P02AtanH4 q11EdgeS003G031082P02AtanH3 q11EdgeS003G031082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2c8f69663b49114c : q11EdgeS003G031082P02AtanH2 = N3.frac (424581677462582969599790582002814740781308432673435673159153793178207) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanH2_exact : hsum (-q11EdgeS003G031082P02AtanDown ^ 2) 2 4 = q11EdgeS003G031082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge8 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (-2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P02AtanH2 = N3.frac (424581677462582969599790582002814740781308432673435673159153793178207) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2c8f69663b49114c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P02AtanH3 = N3.frac (3210998639779959890700498973246887226638106109) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_407ba69ae75c0ad2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2334634750401247921 : Int) * (3210998639779959890700498973246887226638106109 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-7496509007921433242981123548888465695318396315668683645613649389 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH3) = N3.frac (-7496509007921433242981123548888465695318396315668683645613649389) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-7496509007921433242981123548888465695318396315668683645613649389 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (424581677462582969599790582002814740781308432673435673159153793178207 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH3)) = N3.frac (424581677462582969599790582002814740781308432673435673159153793178207) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (424581677462582969599790582002814740781308432673435673159153793178207 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (424581677462582969599790582002814740781308432673435673159153793178207 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH3)) = q11EdgeS003G031082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P02AtanDown ^ 2) 2 3 q11EdgeS003G031082P02AtanH3 q11EdgeS003G031082P02AtanH2 q11EdgeS003G031082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_78ae54ab0843aa66 : q11EdgeS003G031082P02AtanH1 = N3.frac (13367057351556477140595712411529235763835557039184432552550954711626196778730371864787287633) (((315 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanH1_exact : hsum (-q11EdgeS003G031082P02AtanDown ^ 2) 1 5 = q11EdgeS003G031082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge8 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (-2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P02AtanH1 = N3.frac (13367057351556477140595712411529235763835557039184432552550954711626196778730371864787287633) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_78ae54ab0843aa66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P02AtanH2 = N3.frac (424581677462582969599790582002814740781308432673435673159153793178207) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2c8f69663b49114c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2334634750401247921 : Int) * (424581677462582969599790582002814740781308432673435673159153793178207 : Int) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (-991243138587800540962418657308418064704294248274092248716987261930500966525269541257647 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH2) = N3.frac (-991243138587800540962418657308418064704294248274092248716987261930500966525269541257647) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 296 : Nat) : Int) + (-991243138587800540962418657308418064704294248274092248716987261930500966525269541257647 : Int) * 3) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (13367057351556477140595712411529235763835557039184432552550954711626196778730371864787287633 : Int) * 3 * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH2)) = N3.frac (13367057351556477140595712411529235763835557039184432552550954711626196778730371864787287633) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (13367057351556477140595712411529235763835557039184432552550954711626196778730371864787287633 : Int) * ((315 * 2 ^ 296 : Nat) : Int) = (13367057351556477140595712411529235763835557039184432552550954711626196778730371864787287633 : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH2)) = q11EdgeS003G031082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P02AtanDown ^ 2) 1 4 q11EdgeS003G031082P02AtanH2 q11EdgeS003G031082P02AtanH1 q11EdgeS003G031082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_50267c7331de01cf : q11EdgeS003G031082P02AtanH0 = N3.frac (757514688302924095765938646111904841041538329688837412543199709448316628599133532370628191757194443010960975597567) (((315 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanH0_exact : hsum (-q11EdgeS003G031082P02AtanDown ^ 2) 0 6 = q11EdgeS003G031082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge8 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (-2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P02AtanH0 = N3.frac (757514688302924095765938646111904841041538329688837412543199709448316628599133532370628191757194443010960975597567) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_50267c7331de01cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P02AtanH1 = N3.frac (13367057351556477140595712411529235763835557039184432552550954711626196778730371864787287633) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_78ae54ab0843aa66
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2334634750401247921 : Int) * (13367057351556477140595712411529235763835557039184432552550954711626196778730371864787287633 : Int) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (-31207196603550222092215188463710508761833287030244952144066329112714541834567153022557161796549839019970260993 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH1) = N3.frac (-31207196603550222092215188463710508761833287030244952144066329112714541834567153022557161796549839019970260993) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 370 : Nat) : Int) + (-31207196603550222092215188463710508761833287030244952144066329112714541834567153022557161796549839019970260993 : Int) * 1) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (757514688302924095765938646111904841041538329688837412543199709448316628599133532370628191757194443010960975597567 : Int) * 1 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH1)) = N3.frac (757514688302924095765938646111904841041538329688837412543199709448316628599133532370628191757194443010960975597567) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (757514688302924095765938646111904841041538329688837412543199709448316628599133532370628191757194443010960975597567 : Int) * ((315 * 2 ^ 370 : Nat) : Int) = (757514688302924095765938646111904841041538329688837412543199709448316628599133532370628191757194443010960975597567 : Int) * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P02AtanDown ^ 2)) * q11EdgeS003G031082P02AtanH1)) = q11EdgeS003G031082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P02AtanDown ^ 2) 0 5 q11EdgeS003G031082P02AtanH1 q11EdgeS003G031082P02AtanH0 q11EdgeS003G031082P02AtanH1_exact hBridge33
theorem q11EdgeS003G031082P02AtanP0_exact : (q11EdgeS003G031082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G031082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_32984ae45340d80c : q11EdgeS003G031082P02AtanP1 = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanP1_exact : (q11EdgeS003G031082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G031082P02AtanP1 = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_32984ae45340d80c
  have hBridge2 : q11EdgeS003G031082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge10 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2334634750401247921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P02AtanP0 * (q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2334634750401247921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (2334634750401247921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P02AtanP0 * (q11EdgeS003G031082P02AtanDown ^ 2)) = q11EdgeS003G031082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02AtanDown ^ 2) 0 q11EdgeS003G031082P02AtanP0 q11EdgeS003G031082P02AtanP1 q11EdgeS003G031082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_efad07fe48ccf7fd : q11EdgeS003G031082P02AtanP2 = N3.frac (5450519417781097179624709394106822241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanP2_exact : (q11EdgeS003G031082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G031082P02AtanP2 = N3.frac (5450519417781097179624709394106822241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_efad07fe48ccf7fd
  have hBridge2 : q11EdgeS003G031082P02AtanP1 = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_32984ae45340d80c
  have hBridge3 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge10 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2334634750401247921 : Int) * (2334634750401247921 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (5450519417781097179624709394106822241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P02AtanP1 * (q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (5450519417781097179624709394106822241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5450519417781097179624709394106822241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (5450519417781097179624709394106822241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P02AtanP1 * (q11EdgeS003G031082P02AtanDown ^ 2)) = q11EdgeS003G031082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02AtanDown ^ 2) 1 q11EdgeS003G031082P02AtanP1 q11EdgeS003G031082P02AtanP2 q11EdgeS003G031082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a4877101cfe3f2f : q11EdgeS003G031082P02AtanP3 = N3.frac (12724972040488526953433634186556610620526006826117810961) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanP3_exact : (q11EdgeS003G031082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G031082P02AtanP3 = N3.frac (12724972040488526953433634186556610620526006826117810961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7a4877101cfe3f2f
  have hBridge2 : q11EdgeS003G031082P02AtanP2 = N3.frac (5450519417781097179624709394106822241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_efad07fe48ccf7fd
  have hBridge3 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge10 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5450519417781097179624709394106822241 : Int) * (2334634750401247921 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (12724972040488526953433634186556610620526006826117810961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P02AtanP2 * (q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (12724972040488526953433634186556610620526006826117810961) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12724972040488526953433634186556610620526006826117810961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (12724972040488526953433634186556610620526006826117810961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P02AtanP2 * (q11EdgeS003G031082P02AtanDown ^ 2)) = q11EdgeS003G031082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02AtanDown ^ 2) 2 q11EdgeS003G031082P02AtanP2 q11EdgeS003G031082P02AtanP3 q11EdgeS003G031082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0800fc516d29a236 : q11EdgeS003G031082P02AtanP4 = N3.frac (29708161923608790577826943455140755525729444975284429228893074899172262081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanP4_exact : (q11EdgeS003G031082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G031082P02AtanP4 = N3.frac (29708161923608790577826943455140755525729444975284429228893074899172262081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0800fc516d29a236
  have hBridge2 : q11EdgeS003G031082P02AtanP3 = N3.frac (12724972040488526953433634186556610620526006826117810961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7a4877101cfe3f2f
  have hBridge3 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge10 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12724972040488526953433634186556610620526006826117810961 : Int) * (2334634750401247921 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (29708161923608790577826943455140755525729444975284429228893074899172262081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P02AtanP3 * (q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (29708161923608790577826943455140755525729444975284429228893074899172262081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29708161923608790577826943455140755525729444975284429228893074899172262081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (29708161923608790577826943455140755525729444975284429228893074899172262081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P02AtanP3 * (q11EdgeS003G031082P02AtanDown ^ 2)) = q11EdgeS003G031082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02AtanDown ^ 2) 3 q11EdgeS003G031082P02AtanP3 q11EdgeS003G031082P02AtanP4 q11EdgeS003G031082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_769da0b50468e75e : q11EdgeS003G031082P02AtanP5 = N3.frac (69357707197404266097046749713334123750782266254580121416506250305725288725000069530868383601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanP5_exact : (q11EdgeS003G031082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G031082P02AtanP5 = N3.frac (69357707197404266097046749713334123750782266254580121416506250305725288725000069530868383601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_769da0b50468e75e
  have hBridge2 : q11EdgeS003G031082P02AtanP4 = N3.frac (29708161923608790577826943455140755525729444975284429228893074899172262081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0800fc516d29a236
  have hBridge3 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge10 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29708161923608790577826943455140755525729444975284429228893074899172262081 : Int) * (2334634750401247921 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (69357707197404266097046749713334123750782266254580121416506250305725288725000069530868383601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P02AtanP4 * (q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (69357707197404266097046749713334123750782266254580121416506250305725288725000069530868383601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69357707197404266097046749713334123750782266254580121416506250305725288725000069530868383601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (69357707197404266097046749713334123750782266254580121416506250305725288725000069530868383601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P02AtanP4 * (q11EdgeS003G031082P02AtanDown ^ 2)) = q11EdgeS003G031082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02AtanDown ^ 2) 4 q11EdgeS003G031082P02AtanP4 q11EdgeS003G031082P02AtanP5 q11EdgeS003G031082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bff19b38ed9634b7 : q11EdgeS003G031082P02AtanP6 = N3.frac (161924913431214745246697412623273176231659281615053204576513446002245091029846242577212544655341118994531743521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanP6_exact : (q11EdgeS003G031082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G031082P02AtanP6 = N3.frac (161924913431214745246697412623273176231659281615053204576513446002245091029846242577212544655341118994531743521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bff19b38ed9634b7
  have hBridge2 : q11EdgeS003G031082P02AtanP5 = N3.frac (69357707197404266097046749713334123750782266254580121416506250305725288725000069530868383601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_769da0b50468e75e
  have hBridge3 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1527951161 : Int) * (-1527951161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2334634750401247921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P02AtanDown ^ 2) = (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanDown) := pow_two q11EdgeS003G031082P02AtanDown
  have hBridge10 : (q11EdgeS003G031082P02AtanDown ^ 2) = N3.frac (2334634750401247921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69357707197404266097046749713334123750782266254580121416506250305725288725000069530868383601 : Int) * (2334634750401247921 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (161924913431214745246697412623273176231659281615053204576513446002245091029846242577212544655341118994531743521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P02AtanP5 * (q11EdgeS003G031082P02AtanDown ^ 2)) = N3.frac (161924913431214745246697412623273176231659281615053204576513446002245091029846242577212544655341118994531743521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161924913431214745246697412623273176231659281615053204576513446002245091029846242577212544655341118994531743521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (161924913431214745246697412623273176231659281615053204576513446002245091029846242577212544655341118994531743521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P02AtanP5 * (q11EdgeS003G031082P02AtanDown ^ 2)) = q11EdgeS003G031082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P02AtanDown ^ 2) 5 q11EdgeS003G031082P02AtanP5 q11EdgeS003G031082P02AtanP6 q11EdgeS003G031082P02AtanP5_exact hBridge19
def q11EdgeS003G031082P02AtanSeries : QI := ⟨((-284225842517148885088836134408970740608031423391320464529544016841167668846328963417300016343131463046150624054416464076675200885110311215568831619 : Rat) / (4095 * 2 ^ 481)), ((-284225842493895724338910117469808327956954310120786467752107905292021222522435228985942783436016204560215132910417964410005932343376306214836321149 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS003G031082P02AtanShifted : QI := ⟨((570218390341771725044918483755358235808217745486207525050359225196640015566078638176999566482489726570956914986125112587764864647900477847163463939411533774381293 : Rat) / (390529632568359375 * 2 ^ 481)), ((570218390343989319268042058793632844935368059425735614656224527199165218677247187278831081030694436515062645530423141357664922790896564490741034693617880487763731 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS003G031082P02AtanPositive : QI := ⟨((3259808156873554007926804290830742744357322984466529603092887407686086657227479813062257810303573614885414562986480827425936766991841210862973751322995729667121389 : Rat) / (390529632568359375 * 2 ^ 481)), ((3259808156875771602162119219012274483332483972554620139314010458668383528641917031053770089308018921805221295167326898132615362201241792860971849974471025439350547 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS003G031082P02AtanValue : QI := ⟨((1469975043247 : Rat) / 1099511627776), ((1469975043249 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_619a465e41a4e8df : q11EdgeS003G031082P02AtanSeries.lo = N3.frac (-284225842517148885088836134408970740608031423391320464529544016841167668846328963417300016343131463046150624054416464076675200885110311215568831619) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa3d4d6c2eaf38ea : q11EdgeS003G031082P02AtanSeries.hi = N3.frac (-284225842493895724338910117469808327956954310120786467752107905292021222522435228985942783436016204560215132910417964410005932343376306214836321149) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanSeries_exact : atser q11EdgeS003G031082P02AtanRatio = q11EdgeS003G031082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082P02AtanRatio q11EdgeS003G031082P02AtanDown q11EdgeS003G031082P02AtanUp q11EdgeS003G031082P02AtanH0 q11EdgeS003G031082P02AtanP6 q11EdgeS003G031082P02AtanSeries
    q11EdgeS003G031082P02AtanDown_exact q11EdgeS003G031082P02AtanUp_exact q11EdgeS003G031082P02AtanH0_exact q11EdgeS003G031082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P02AtanDown = N3.frac (-1527951161) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G031082P02AtanUp = N3.frac (-12223609287) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P02AtanH0 = N3.frac (757514688302924095765938646111904841041538329688837412543199709448316628599133532370628191757194443010960975597567) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_50267c7331de01cf
  have hBridge7 : q11EdgeS003G031082P02AtanP6 = N3.frac (161924913431214745246697412623273176231659281615053204576513446002245091029846242577212544655341118994531743521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bff19b38ed9634b7
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1527951161 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527951160 rfl
  have hBridge11 : q11EdgeS003G031082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-1527951161 : Int) * (757514688302924095765938646111904841041538329688837412543199709448316628599133532370628191757194443010960975597567 : Int) * (((315 * 2 ^ 407 : Nat) : Int) : Int) = (-1157445447467005991820441138581453137790938940074059893235617958706418062163651884379732427894735879301346158389995166425287 : Int) * 137438953472 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanH0) = N3.frac (-1157445447467005991820441138581453137790938940074059893235617958706418062163651884379732427894735879301346158389995166425287) (((315 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G031082P02AtanDown) = N3.frac (1527951161) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1527951161) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1527951161 : Int) * (161924913431214745246697412623273176231659281615053204576513446002245091029846242577212544655341118994531743521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (247413359472049063640010543033426305243321404300146499009454233151241195445604251997339539749892807618733930164266177881 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G031082P02AtanDown) * q11EdgeS003G031082P02AtanP6) = N3.frac (247413359472049063640010543033426305243321404300146499009454233151241195445604251997339539749892807618733930164266177881) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (247413359472049063640010543033426305243321404300146499009454233151241195445604251997339539749892807618733930164266177881 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (247413359472049063640010543033426305243321404300146499009454233151241195445604251997339539749892807618733930164266177881 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G031082P02AtanDown) * q11EdgeS003G031082P02AtanP6) / (13 : Rat)) = N3.frac (247413359472049063640010543033426305243321404300146499009454233151241195445604251997339539749892807618733930164266177881) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-1157445447467005991820441138581453137790938940074059893235617958706418062163651884379732427894735879301346158389995166425287 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (247413359472049063640010543033426305243321404300146499009454233151241195445604251997339539749892807618733930164266177881 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-284225842517148885088836134408970740608031423391320464529544016841167668846328963417300016343131463046150624054416464076675200885110311215568831619 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanH0) - (((-q11EdgeS003G031082P02AtanDown) * q11EdgeS003G031082P02AtanP6) / (13 : Rat))) = N3.frac (-284225842517148885088836134408970740608031423391320464529544016841167668846328963417300016343131463046150624054416464076675200885110311215568831619) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-1157445447467005991820441138581453137790938940074059893235617958706418062163651884379732427894735879301346158389995166425287 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (247413359472049063640010543033426305243321404300146499009454233151241195445604251997339539749892807618733930164266177881 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-284225842517148885088835978538554273217121330184678353470971713548682959754034587461133131061178332315471865730506421644206401082734307727876766589 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanH0) + (((-q11EdgeS003G031082P02AtanDown) * q11EdgeS003G031082P02AtanP6) / (13 : Rat))) = N3.frac (-284225842517148885088835978538554273217121330184678353470971713548682959754034587461133131061178332315471865730506421644206401082734307727876766589) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12223609287 : Int) * 137438953472 - (-1527951161 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G031082P02AtanUp - q11EdgeS003G031082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-284225842517148885088835978538554273217121330184678353470971713548682959754034587461133131061178332315471865730506421644206401082734307727876766589 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 481 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-284225842493895724338910117469808327956954310120786467752107905292021222522435228985942783436016204560215132910417964410005932343376306214836321149 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanH0) + (((-q11EdgeS003G031082P02AtanDown) * q11EdgeS003G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P02AtanUp - q11EdgeS003G031082P02AtanDown)) = N3.frac (-284225842493895724338910117469808327956954310120786467752107905292021222522435228985942783436016204560215132910417964410005932343376306214836321149) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G031082P02AtanSeries.lo = N3.frac (-284225842517148885088836134408970740608031423391320464529544016841167668846328963417300016343131463046150624054416464076675200885110311215568831619) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_619a465e41a4e8df
  have hBridge53 : q11EdgeS003G031082P02AtanSeries.hi = N3.frac (-284225842493895724338910117469808327956954310120786467752107905292021222522435228985942783436016204560215132910417964410005932343376306214836321149) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa3d4d6c2eaf38ea
  have hInt54 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-284225842517148885088836134408970740608031423391320464529544016841167668846328963417300016343131463046150624054416464076675200885110311215568831619 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (-284225842517148885088836134408970740608031423391320464529544016841167668846328963417300016343131463046150624054416464076675200885110311215568831619 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanH0) - (((-q11EdgeS003G031082P02AtanDown) * q11EdgeS003G031082P02AtanP6) / (13 : Rat))) = q11EdgeS003G031082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-284225842493895724338910117469808327956954310120786467752107905292021222522435228985942783436016204560215132910417964410005932343376306214836321149 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (-284225842493895724338910117469808327956954310120786467752107905292021222522435228985942783436016204560215132910417964410005932343376306214836321149 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G031082P02AtanDown * q11EdgeS003G031082P02AtanH0) + (((-q11EdgeS003G031082P02AtanDown) * q11EdgeS003G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P02AtanUp - q11EdgeS003G031082P02AtanDown)) = q11EdgeS003G031082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_101655ee283fdc87 : q11EdgeS003G031082P02AtanShifted.lo = N3.frac (570218390341771725044918483755358235808217745486207525050359225196640015566078638176999566482489726570956914986125112587764864647900477847163463939411533774381293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8048748bb08657e : q11EdgeS003G031082P02AtanShifted.hi = N3.frac (570218390343989319268042058793632844935368059425735614656224527199165218677247187278831081030694436515062645530423141357664922790896564490741034693617880487763731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanShifted_exact : atanS q11EdgeS003G031082P02AtanReduced = q11EdgeS003G031082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082P02AtanReduced q11EdgeS003G031082P02AtanRatio q11EdgeS003G031082P02AtanIndex q11EdgeS003G031082P02AtanSeries q11EdgeS003G031082P02AtanShifted
    q11EdgeS003G031082P02AtanIndex_exact q11EdgeS003G031082P02AtanRatio_exact q11EdgeS003G031082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082P02AtanSeries.lo = N3.frac (-284225842517148885088836134408970740608031423391320464529544016841167668846328963417300016343131463046150624054416464076675200885110311215568831619) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_619a465e41a4e8df
  have hBridge9 : q11EdgeS003G031082P02AtanSeries.hi = N3.frac (-284225842493895724338910117469808327956954310120786467752107905292021222522435228985942783436016204560215132910417964410005932343376306214836321149) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa3d4d6c2eaf38ea
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (-284225842517148885088836134408970740608031423391320464529544016841167668846328963417300016343131463046150624054416464076675200885110311215568831619 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (570218390341771725044918483755358235808217745486207525050359225196640015566078638176999566482489726570956914986125112587764864647900477847163463939411533774381293 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G031082P02AtanSeries.lo) = N3.frac (570218390341771725044918483755358235808217745486207525050359225196640015566078638176999566482489726570956914986125112587764864647900477847163463939411533774381293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (-284225842493895724338910117469808327956954310120786467752107905292021222522435228985942783436016204560215132910417964410005932343376306214836321149 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (570218390343989319268042058793632844935368059425735614656224527199165218677247187278831081030694436515062645530423141357664922790896564490741034693617880487763731 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G031082P02AtanSeries.hi) = N3.frac (570218390343989319268042058793632844935368059425735614656224527199165218677247187278831081030694436515062645530423141357664922790896564490741034693617880487763731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082P02AtanShifted.lo = N3.frac (570218390341771725044918483755358235808217745486207525050359225196640015566078638176999566482489726570956914986125112587764864647900477847163463939411533774381293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_101655ee283fdc87
  have hBridge21 : q11EdgeS003G031082P02AtanShifted.hi = N3.frac (570218390343989319268042058793632844935368059425735614656224527199165218677247187278831081030694436515062645530423141357664922790896564490741034693617880487763731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8048748bb08657e
  have hInt22 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (570218390341771725044918483755358235808217745486207525050359225196640015566078638176999566482489726570956914986125112587764864647900477847163463939411533774381293 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (570218390341771725044918483755358235808217745486207525050359225196640015566078638176999566482489726570956914986125112587764864647900477847163463939411533774381293 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G031082P02AtanSeries.lo) = q11EdgeS003G031082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (570218390343989319268042058793632844935368059425735614656224527199165218677247187278831081030694436515062645530423141357664922790896564490741034693617880487763731 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (570218390343989319268042058793632844935368059425735614656224527199165218677247187278831081030694436515062645530423141357664922790896564490741034693617880487763731 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G031082P02AtanSeries.hi) = q11EdgeS003G031082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a4dbcf024dd5bfdc : q11EdgeS003G031082P02AtanPositive.lo = N3.frac (3259808156873554007926804290830742744357322984466529603092887407686086657227479813062257810303573614885414562986480827425936766991841210862973751322995729667121389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e470b5dc0476c83 : q11EdgeS003G031082P02AtanPositive.hi = N3.frac (3259808156875771602162119219012274483332483972554620139314010458668383528641917031053770089308018921805221295167326898132615362201241792860971849974471025439350547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P02AtanPositive_exact : atanP q11EdgeS003G031082P02AtanMagnitude = q11EdgeS003G031082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082P02AtanMagnitude q11EdgeS003G031082P02AtanReduced q11EdgeS003G031082P02AtanShifted q11EdgeS003G031082P02AtanPositive
    q11EdgeS003G031082P02AtanReduced_exact q11EdgeS003G031082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P02AtanMagnitude = N3.frac (2351864963620724955221) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (1 : Int) * 560262680825000000000 < (2351864963620724955221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1791602282795724955220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082P02AtanShifted.lo = N3.frac (570218390341771725044918483755358235808217745486207525050359225196640015566078638176999566482489726570956914986125112587764864647900477847163463939411533774381293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_101655ee283fdc87
  have hBridge24 : q11EdgeS003G031082P02AtanShifted.hi = N3.frac (570218390343989319268042058793632844935368059425735614656224527199165218677247187278831081030694436515062645530423141357664922790896564490741034693617880487763731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8048748bb08657e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (570218390343989319268042058793632844935368059425735614656224527199165218677247187278831081030694436515062645530423141357664922790896564490741034693617880487763731 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (3259808156873554007926804290830742744357322984466529603092887407686086657227479813062257810303573614885414562986480827425936766991841210862973751322995729667121389 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P02AtanShifted.hi) = N3.frac (3259808156873554007926804290830742744357322984466529603092887407686086657227479813062257810303573614885414562986480827425936766991841210862973751322995729667121389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (570218390341771725044918483755358235808217745486207525050359225196640015566078638176999566482489726570956914986125112587764864647900477847163463939411533774381293 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (3259808156875771602162119219012274483332483972554620139314010458668383528641917031053770089308018921805221295167326898132615362201241792860971849974471025439350547 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P02AtanShifted.lo) = N3.frac (3259808156875771602162119219012274483332483972554620139314010458668383528641917031053770089308018921805221295167326898132615362201241792860971849974471025439350547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082P02AtanPositive.lo = N3.frac (3259808156873554007926804290830742744357322984466529603092887407686086657227479813062257810303573614885414562986480827425936766991841210862973751322995729667121389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4dbcf024dd5bfdc
  have hBridge46 : q11EdgeS003G031082P02AtanPositive.hi = N3.frac (3259808156875771602162119219012274483332483972554620139314010458668383528641917031053770089308018921805221295167326898132615362201241792860971849974471025439350547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e470b5dc0476c83
  have hInt47 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (3259808156873554007926804290830742744357322984466529603092887407686086657227479813062257810303573614885414562986480827425936766991841210862973751322995729667121389 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (3259808156873554007926804290830742744357322984466529603092887407686086657227479813062257810303573614885414562986480827425936766991841210862973751322995729667121389 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P02AtanShifted.hi) = q11EdgeS003G031082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (3259808156875771602162119219012274483332483972554620139314010458668383528641917031053770089308018921805221295167326898132615362201241792860971849974471025439350547 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (3259808156875771602162119219012274483332483972554620139314010458668383528641917031053770089308018921805221295167326898132615362201241792860971849974471025439350547 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P02AtanShifted.lo) = q11EdgeS003G031082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082P02AtanValue_exact : atanI q11EdgeS003G031082P02AtanArgument = q11EdgeS003G031082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082P02AtanArgument q11EdgeS003G031082P02AtanMagnitude q11EdgeS003G031082P02AtanPositive q11EdgeS003G031082P02AtanValue
    q11EdgeS003G031082P02AtanMagnitude_exact q11EdgeS003G031082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P02AtanArgument = N3.frac (2351864963620724955221) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (2351864963620724955221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2351864963620724955221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P02AtanPositive.lo = N3.frac (3259808156873554007926804290830742744357322984466529603092887407686086657227479813062257810303573614885414562986480827425936766991841210862973751322995729667121389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4dbcf024dd5bfdc
  have hBridge10 : q11EdgeS003G031082P02AtanPositive.hi = N3.frac (3259808156875771602162119219012274483332483972554620139314010458668383528641917031053770089308018921805221295167326898132615362201241792860971849974471025439350547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e470b5dc0476c83
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1469975043247 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) ≤ (3259808156873554007926804290830742744357322984466529603092887407686086657227479813062257810303573614885414562986480827425936766991841210862973751322995729667121389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1753963307732339182949792922693968318226678429811705239101033398322488699627814471466505650666777059973100563001861074347483473577687016288100266993493047576100864 rfl
  have hInt13 : (3259808156873554007926804290830742744357322984466529603092887407686086657227479813062257810303573614885414562986480827425936766991841210862973751322995729667121389 : Int) * 1099511627776 < ((1469975043247 : Int)+1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 684307320919086786652341907018521004824871366142628421552700379613664191620304923673694676642831327382606850279037996536622105876102795481243733006506952423899135 rfl
  have hBridge14 : (rdn q11EdgeS003G031082P02AtanPositive.lo) = N3.frac (1469975043247) 1099511627776 := root129_rdn_cert (1469975043247 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1469975043249 : Int)-1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) < (3259808156875771602162119219012274483332483972554620139314010458668383528641917031053770089308018921805221295167326898132615362201241792860971849974471025439350547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1753963326498703882216156034568679039564100194005065238787968468546364869184314316395433474717785468102738761314734856608407383984549026155389225368225496245993471 rfl
  have hInt17 : (3259808156875771602162119219012274483332483972554620139314010458668383528641917031053770089308018921805221295167326898132615362201241792860971849974471025439350547 : Int) * 1099511627776 ≤ (1469975043249 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 684307302152722087385978795143810283487449601949268421865765309389788022063805078744766852591822919252968651966164214275698195469240785613954774631774503754006528 rfl
  have hBridge18 : (rup q11EdgeS003G031082P02AtanPositive.hi) = N3.frac (1469975043249) 1099511627776 := root129_rup_cert (1469975043249 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082P02AtanValue.lo = N3.frac (1469975043247) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G031082P02AtanValue.hi = N3.frac (1469975043249) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1469975043247 : Int) * 1099511627776 = (1469975043247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082P02AtanPositive.lo) = q11EdgeS003G031082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1469975043249 : Int) * 1099511627776 = (1469975043249 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082P02AtanPositive.hi) = q11EdgeS003G031082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082P02 : EV := ⟨⟨((-118435404545 : Rat) / 1099511627776), ((-118435404541 : Rat) / 1099511627776)⟩, ⟨((683974279009 : Rat) / 1099511627776), ((341987139505 : Rat) / 549755813888)⟩, ⟨((1469975043247 : Rat) / 1099511627776), ((1469975043249 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G031082P02AtU_exact : edge q11EdgeS003G031082P02U q11EdgeS003G031082Y = q11EdgeS003G031082P02 := by
  refine q11Edge082_exact q11EdgeS003G031082P02U q11EdgeS003G031082Y q11EdgeS003G031082P02LogArgument q11EdgeS003G031082P02AtanArgument q11EdgeS003G031082P02LogValue q11EdgeS003G031082P02AtanValue q11EdgeS003G031082P02
    q11EdgeS003G031082P02LogArgument_exact q11EdgeS003G031082P02AtanArgument_exact q11EdgeS003G031082P02LogValue_exact q11EdgeS003G031082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P02U = N3.frac (2351864963620724955221) (1297885322022877645000) := rfl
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
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (2351864963620724955221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2351864963620724955221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082P02LogValue.lo = N3.frac (683974279009) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G031082P02LogValue.hi = N3.frac (341987139505) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (683974279009 : Int) * (1099511627776 : Int) = (683974279009 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.lo) = N3.frac (683974279009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (341987139505 : Int) * (549755813888 : Int) = (341987139505 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.hi) = N3.frac (341987139505) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082P02AtanValue.lo = N3.frac (1469975043247) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G031082P02AtanValue.hi = N3.frac (1469975043249) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((683974279009 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-415537348767 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.lo) - (1 : Rat)) = N3.frac (-415537348767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2351864963620724955221 : Int) * (-415537348767 : Int) * (1427040003083952140565631467520000 : Int) = (-977287731640952952827049134562507 : Int) * 1297885322022877645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.lo) - (1 : Rat))) = N3.frac (-977287731640952952827049134562507) (1427040003083952140565631467520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (1469975043247 : Int) * (4459500009637350439267598336 : Int) = (2573662995235654789496171875 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082P02AtanValue.lo) = N3.frac (2573662995235654789496171875) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-977287731640952952827049134562507 : Int) * 4459500009637350439267598336 + (2573662995235654789496171875 : Int) * 1427040003083952140565631467520000) * (1427040003083952140565631467520000 : Int) = (-153715573165543420188274134562507 : Int) * 1427040003083952140565631467520000 * 4459500009637350439267598336 := rfl
  have hBridge57 : ((q11EdgeS003G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P02AtanValue.lo)) = N3.frac (-153715573165543420188274134562507) (1427040003083952140565631467520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((341987139505 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-207768674383 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.hi) - (1 : Rat)) = N3.frac (-207768674383) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2351864963620724955221 : Int) * (-207768674383 : Int) * (713520001541976070282815733760000 : Int) = (-488643865819300543931714204803643 : Int) * 1297885322022877645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.hi) - (1 : Rat))) = N3.frac (-488643865819300543931714204803643) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (1469975043249 : Int) * (4459500009637350439267598336 : Int) = (2573662995239156431251328125 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082P02AtanValue.hi) = N3.frac (2573662995239156431251328125) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-488643865819300543931714204803643 : Int) * 4459500009637350439267598336 + (2573662995239156431251328125 : Int) * 713520001541976070282815733760000) * (713520001541976070282815733760000 : Int) = (-76857786581035514931501704803643 : Int) * 713520001541976070282815733760000 * 4459500009637350439267598336 := rfl
  have hBridge77 : ((q11EdgeS003G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P02AtanValue.hi)) = N3.frac (-76857786581035514931501704803643) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1427040003083952140565631467520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-118435404545 : Int) * 1427040003083952140565631467520000 ≤ (-153715573165543420188274134562507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1378448318493633898173494689005568 rfl
  have hInt80 : (-153715573165543420188274134562507 : Int) * 1099511627776 < ((-118435404545 : Int)+1) * 1427040003083952140565631467520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48591684590318242392136778514431 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P02AtanValue.lo))) = N3.frac (-118435404545) 1099511627776 := root129_rdn_cert (-118435404545 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (713520001541976070282815733760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-118435404541 : Int)-1) * 713520001541976070282815733760000 < (-76857786581035514931501704803643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457630924026913189935613353132031 rfl
  have hInt84 : (-76857786581035514931501704803643 : Int) * 1099511627776 ≤ (-118435404541 : Int) * 713520001541976070282815733760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255889077515062880347202380627968 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P02AtanValue.hi))) = N3.frac (-118435404541) 1099511627776 := root129_rup_cert (-118435404541 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082P02.g.lo = N3.frac (-118435404545) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-118435404545 : Int) * 1099511627776 = (-118435404545 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P02AtanValue.lo))) = q11EdgeS003G031082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082P02.g.hi = N3.frac (-118435404541) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-118435404541 : Int) * 1099511627776 = (-118435404541 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P02AtanValue.hi))) = q11EdgeS003G031082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082P02.l.lo = N3.frac (683974279009) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (683974279009 : Int) * 1099511627776 = (683974279009 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.lo) = q11EdgeS003G031082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082P02.l.hi = N3.frac (341987139505) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (341987139505 : Int) * 549755813888 = (341987139505 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P02LogValue.hi) = q11EdgeS003G031082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082P02.a.lo = N3.frac (1469975043247) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1469975043247 : Int) * 1099511627776 = (1469975043247 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G031082P02AtanValue.lo = q11EdgeS003G031082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082P02.a.hi = N3.frac (1469975043249) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1469975043249 : Int) * 1099511627776 = (1469975043249 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G031082P02AtanValue.hi = q11EdgeS003G031082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082P02_exact : edge (q11EdgeS003G031082X - pinnedEdge 2) q11EdgeS003G031082Y = q11EdgeS003G031082P02 := by
  rw [q11EdgeS003G031082P02U_exact]
  exact q11EdgeS003G031082P02AtU_exact

end Li2Lean.P0.Q11Data
end
