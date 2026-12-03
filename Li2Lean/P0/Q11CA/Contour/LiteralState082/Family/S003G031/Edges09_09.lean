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
def q11EdgeS003G031082F00U : Rat := ((3649750285643602600221 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082F00LogArgument : Rat := ((13634571419080774595261520932981232349248841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082F00AtanArgument : Rat := ((3649750285643602600221 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082F00U_exact : q11EdgeS003G031082X + frequencyEdge 0 = q11EdgeS003G031082F00U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 2 + (1 : Int) * 1297885322022877645000) * (1297885322022877645000 : Int) = (3649750285643602600221 : Int) * 1297885322022877645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G031082X + frequencyEdge 0) = N3.frac (3649750285643602600221) (1297885322022877645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082F00U = N3.frac (3649750285643602600221) (1297885322022877645000) := rfl
  have hInt9 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3649750285643602600221 : Int) * 1297885322022877645000 = (3649750285643602600221 : Int) * 1297885322022877645000 := rfl
  have hBridge12 : (q11EdgeS003G031082X + frequencyEdge 0) = q11EdgeS003G031082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082F00LogArgument_exact : q11EdgeS003G031082F00U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082F00LogArgument := by
  have hBridge1 : q11EdgeS003G031082F00U = N3.frac (3649750285643602600221) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3649750285643602600221 : Int) * (3649750285643602600221 : Int) * (1684506309122428803295376766640746025000000 : Int) = (13320677147555558772580895932981232349248841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082F00U * q11EdgeS003G031082F00U) = N3.frac (13320677147555558772580895932981232349248841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00U ^ 2) = (q11EdgeS003G031082F00U * q11EdgeS003G031082F00U) := pow_two q11EdgeS003G031082F00U
  have hBridge8 : (q11EdgeS003G031082F00U ^ 2) = N3.frac (13320677147555558772580895932981232349248841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13320677147555558772580895932981232349248841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (13634571419080774595261520932981232349248841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082F00U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (13634571419080774595261520932981232349248841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082F00LogArgument = N3.frac (13634571419080774595261520932981232349248841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13634571419080774595261520932981232349248841 : Int) * 1684506309122428803295376766640746025000000 = (13634571419080774595261520932981232349248841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082F00U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082F00AtanArgument_exact : q11EdgeS003G031082F00U / q11EdgeS003G031082Y = q11EdgeS003G031082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G031082F00U = N3.frac (3649750285643602600221) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3649750285643602600221 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (3649750285643602600221 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082F00U / q11EdgeS003G031082Y) = N3.frac (3649750285643602600221) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082F00AtanArgument = N3.frac (3649750285643602600221) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3649750285643602600221 : Int) * 560262680825000000000 = (3649750285643602600221 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082F00U / q11EdgeS003G031082Y) = q11EdgeS003G031082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082F00LogK : Int := 3
def q11EdgeS003G031082F00LogDown : Rat := ((556222679823 : Rat) / 549755813888)
def q11EdgeS003G031082F00LogUp : Rat := ((1112445359647 : Rat) / 1099511627776)
def q11EdgeS003G031082F00LogY : Rat := ((6466865935 : Rat) / 1105978493711)
theorem q11EdgeS003G031082F00LogK_exact : logRed q11EdgeS003G031082F00LogArgument = q11EdgeS003G031082F00LogK := by
  have hBridge1 : q11EdgeS003G031082F00LogArgument = N3.frac (13634571419080774595261520932981232349248841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (700671992820422053969215828671950625952761 : Int) * 13634571419080774595261520932981232349248841 + (-5671312880054855398097725945662702206783452 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082F00LogArgument.num = (13634571419080774595261520932981232349248841 : Int) ∧ q11EdgeS003G031082F00LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (700671992820422053969215828671950625952761) (-5671312880054855398097725945662702206783452) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13634571419080774595261520932981232349248841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13634571419080774595261520932981232349248841 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13634571419080774595261520932981232349248841 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1684506309122428803295376766640746025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1684506309122428803295376766640746025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1684506309122428803295376766640746025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13476050472979430426363014133125968200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13634571419080774595261520932981232349248841 : Int) * 1 * (13476050472979430426363014133125968200000000 : Int) = (13634571419080774595261520932981232349248841 : Int) * 1684506309122428803295376766640746025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082F00LogArgument / pow2z (3 : Int)) = N3.frac (13634571419080774595261520932981232349248841) (13476050472979430426363014133125968200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13476050472979430426363014133125968200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13476050472979430426363014133125968199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13634571419080774595261520932981232349248841 : Int) * 3 ≤ (4 : Int) * 13476050472979430426363014133125968200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13000487634675397919667493733560175752253477 rfl
  have hBridge42 : (q11EdgeS003G031082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13476050472979430426363014133125968200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13476050472979430426363014133125968199999999 rfl
  have hInt45 : (2 : Int) * 13476050472979430426363014133125968200000000 ≤ (13634571419080774595261520932981232349248841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13951613311283462933058534532691760647746523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G031082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G031082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13634571419080774595261520932981232349248841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G031082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G031082F00LogDown_exact : rdn (q11EdgeS003G031082F00LogArgument / pow2z q11EdgeS003G031082F00LogK) = q11EdgeS003G031082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G031082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G031082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F00LogArgument = N3.frac (13634571419080774595261520932981232349248841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13476050472979430426363014133125968200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13634571419080774595261520932981232349248841 : Int) * 1 * (13476050472979430426363014133125968200000000 : Int) = (13634571419080774595261520932981232349248841 : Int) * 1684506309122428803295376766640746025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F00LogArgument / pow2z q11EdgeS003G031082F00LogK) = N3.frac (13634571419080774595261520932981232349248841) (13476050472979430426363014133125968200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13476050472979430426363014133125968200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1112445359646 : Int) * 13476050472979430426363014133125968200000000 ≤ (13634571419080774595261520932981232349248841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377855047304080361794368310102441591407616 rfl
  have hInt18 : (13634571419080774595261520932981232349248841 : Int) * 1099511627776 < ((1112445359646 : Int)+1) * 13476050472979430426363014133125968200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13098195425675350064568645823023526608592383 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082F00LogArgument / pow2z q11EdgeS003G031082F00LogK)) = N3.frac (1112445359646) 1099511627776 := root129_rdn_cert (1112445359646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082F00LogDown = N3.frac (556222679823) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1112445359646 : Int) * 549755813888 = (556222679823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082F00LogArgument / pow2z q11EdgeS003G031082F00LogK)) = q11EdgeS003G031082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082F00LogUp_exact : rup (q11EdgeS003G031082F00LogArgument / pow2z q11EdgeS003G031082F00LogK) = q11EdgeS003G031082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G031082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G031082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F00LogArgument = N3.frac (13634571419080774595261520932981232349248841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13476050472979430426363014133125968200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13634571419080774595261520932981232349248841 : Int) * 1 * (13476050472979430426363014133125968200000000 : Int) = (13634571419080774595261520932981232349248841 : Int) * 1684506309122428803295376766640746025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F00LogArgument / pow2z q11EdgeS003G031082F00LogK) = N3.frac (13634571419080774595261520932981232349248841) (13476050472979430426363014133125968200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13476050472979430426363014133125968200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1112445359647 : Int)-1) * 13476050472979430426363014133125968200000000 < (13634571419080774595261520932981232349248841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377855047304080361794368310102441591407615 rfl
  have hInt18 : (13634571419080774595261520932981232349248841 : Int) * 1099511627776 ≤ (1112445359647 : Int) * 13476050472979430426363014133125968200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13098195425675350064568645823023526608592384 rfl
  have hBridge19 : (rup (q11EdgeS003G031082F00LogArgument / pow2z q11EdgeS003G031082F00LogK)) = N3.frac (1112445359647) 1099511627776 := root129_rup_cert (1112445359647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082F00LogUp = N3.frac (1112445359647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1112445359647 : Int) * 1099511627776 = (1112445359647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082F00LogArgument / pow2z q11EdgeS003G031082F00LogK)) = q11EdgeS003G031082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082F00LogY_exact : logCoordinate q11EdgeS003G031082F00LogDown = q11EdgeS003G031082F00LogY := by
  have hBridge1 : q11EdgeS003G031082F00LogDown = N3.frac (556222679823) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((556222679823 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (6466865935 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082F00LogDown - (1 : Rat)) = N3.frac (6466865935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((556222679823 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1105978493711 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082F00LogDown + (1 : Rat)) = N3.frac (1105978493711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6466865935 : Int) * 549755813888 * (1105978493711 : Int) = (6466865935 : Int) * 549755813888 * (1105978493711 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082F00LogDown - (1 : Rat)) / (q11EdgeS003G031082F00LogDown + (1 : Rat))) = N3.frac (6466865935) (1105978493711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082F00LogDown = ((q11EdgeS003G031082F00LogDown - (1 : Rat)) / (q11EdgeS003G031082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082F00LogDown = N3.frac (6466865935) (1105978493711) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt23 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6466865935 : Int) * 1105978493711 = (6466865935 : Int) * 1105978493711 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082F00LogDown = q11EdgeS003G031082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082F00LogH0 : Rat := ((271085921702222859622775624368909284365445302270838204830067716762060865072457082078825802128192532129094252443451751429924 : Rat) / 271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499)
def q11EdgeS003G031082F00LogH1 : Rat := ((73874797747840409092755794246145075653028693248589525750876326167676659369457589142147652610933953 : Rat) / 221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619)
def q11EdgeS003G031082F00LogH2 : Rat := ((181186523725672934891697608196191270626083109905931246170329088686183426464 : Rat) / 905910494653550559183880708107520808929614363294248857350203009783624911695)
def q11EdgeS003G031082F00LogH3 : Rat := ((21160963174862012704019875141156837719084398461337 : Rat) / 148122803242426563568555004399834066111668993930659)
def q11EdgeS003G031082F00LogH4 : Rat := ((13455449097258968502884756 : Rat) / 121095654426573994188600579)
def q11EdgeS003G031082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082F00LogP1 : Rat := ((41820355021263424225 : Rat) / 1223188428551252466551521)
def q11EdgeS003G031082F00LogP2 : Rat := ((1748942094104512899662332959772316850625 : Rat) / 1496189931741682460288434387877111778905747413441)
def q11EdgeS003G031082F00LogP3 : Rat := ((73141379287082634257862273778384054842458104480955331390625 : Rat) / 1830122211421314260977536784055597593797200733927775469394349514714393761)
def q11EdgeS003G031082F00LogP4 : Rat := ((3058798448530678855181827945374656068823940795111494915266507816509318562890625 : Rat) / 2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481)
def q11EdgeS003G031082F00LogP5 : Rat := ((127920037056042747144577286649457271914583075105419231899879799053936747744891862940285701650390625 : Rat) / 2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601)
def q11EdgeS003G031082F00LogP6 : Rat := ((5349661364016880595561815484886617923126232716631252591851863378125095832028437868390539602893272543065913496337890625 : Rat) / 3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121)
theorem q11EdgeS003G031082F00LogH6_exact : hsum (q11EdgeS003G031082F00LogY ^ 2) 6 0 = q11EdgeS003G031082F00LogH6 := by
  have hBridge1 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt2 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge6 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge8 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082F00LogH5_exact : hsum (q11EdgeS003G031082F00LogY ^ 2) 5 1 = q11EdgeS003G031082F00LogH5 := by
  have hBridge1 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt2 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge6 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge8 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41820355021263424225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1223188428551252466551521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH6)) = q11EdgeS003G031082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 5 0 q11EdgeS003G031082F00LogH6 q11EdgeS003G031082F00LogH5 q11EdgeS003G031082F00LogH6_exact hBridge32
theorem q11EdgeS003G031082F00LogH4_exact : hsum (q11EdgeS003G031082F00LogY ^ 2) 4 2 = q11EdgeS003G031082F00LogH4 := by
  have hBridge1 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt2 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge6 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge8 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F00LogH4 = N3.frac (13455449097258968502884756) (121095654426573994188600579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13455072714063777132066731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41820355021263424225 : Int) * (1 : Int) * (13455072714063777132066731 : Int) = (41820355021263424225 : Int) * 1223188428551252466551521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH5) = N3.frac (41820355021263424225) (13455072714063777132066731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13455072714063777132066731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121095654426573994188600579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13455072714063777132066731 + (41820355021263424225 : Int) * 9) * (121095654426573994188600579 : Int) = (13455449097258968502884756 : Int) * 9 * 13455072714063777132066731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH5)) = N3.frac (13455449097258968502884756) (121095654426573994188600579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121095654426573994188600579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121095654426573994188600579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13455449097258968502884756 : Int) * 121095654426573994188600579 = (13455449097258968502884756 : Int) * 121095654426573994188600579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH5)) = q11EdgeS003G031082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 4 1 q11EdgeS003G031082F00LogH5 q11EdgeS003G031082F00LogH4 q11EdgeS003G031082F00LogH5_exact hBridge32
theorem q11EdgeS003G031082F00LogH3_exact : hsum (q11EdgeS003G031082F00LogY ^ 2) 3 3 = q11EdgeS003G031082F00LogH3 := by
  have hBridge1 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt2 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge6 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge8 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F00LogH3 = N3.frac (21160963174862012704019875141156837719084398461337) (148122803242426563568555004399834066111668993930659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F00LogH4 = N3.frac (13455449097258968502884756) (121095654426573994188600579) := rfl
  have hInt19 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121095654426573994188600579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148122803242426563568555004399834066111668993930659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41820355021263424225 : Int) * (13455449097258968502884756 : Int) * (148122803242426563568555004399834066111668993930659 : Int) = (562711658217908512017369751971131703113614100 : Int) * 1223188428551252466551521 * 121095654426573994188600579 := rfl
  have hBridge23 : ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH4) = N3.frac (562711658217908512017369751971131703113614100) (148122803242426563568555004399834066111668993930659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148122803242426563568555004399834066111668993930659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148122803242426563568555004399834066111668993930659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148122803242426563568555004399834066111668993930659 + (562711658217908512017369751971131703113614100 : Int) * 7) * (148122803242426563568555004399834066111668993930659 : Int) = (21160963174862012704019875141156837719084398461337 : Int) * 7 * 148122803242426563568555004399834066111668993930659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH4)) = N3.frac (21160963174862012704019875141156837719084398461337) (148122803242426563568555004399834066111668993930659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148122803242426563568555004399834066111668993930659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148122803242426563568555004399834066111668993930659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21160963174862012704019875141156837719084398461337 : Int) * 148122803242426563568555004399834066111668993930659 = (21160963174862012704019875141156837719084398461337 : Int) * 148122803242426563568555004399834066111668993930659 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH4)) = q11EdgeS003G031082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 3 2 q11EdgeS003G031082F00LogH4 q11EdgeS003G031082F00LogH3 q11EdgeS003G031082F00LogH4_exact hBridge32
theorem q11EdgeS003G031082F00LogH2_exact : hsum (q11EdgeS003G031082F00LogY ^ 2) 2 4 = q11EdgeS003G031082F00LogH2 := by
  have hBridge1 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt2 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge6 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge8 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F00LogH2 = N3.frac (181186523725672934891697608196191270626083109905931246170329088686183426464) (905910494653550559183880708107520808929614363294248857350203009783624911695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F00LogH3 = N3.frac (21160963174862012704019875141156837719084398461337) (148122803242426563568555004399834066111668993930659) := rfl
  have hInt19 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148122803242426563568555004399834066111668993930659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181182098930710111836776141621504161785922872658849771470040601956724982339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41820355021263424225 : Int) * (21160963174862012704019875141156837719084398461337 : Int) * (181182098930710111836776141621504161785922872658849771470040601956724982339 : Int) = (884958992564610984293314937421768032047449416294940057697345891688825 : Int) * 1223188428551252466551521 * 148122803242426563568555004399834066111668993930659 := rfl
  have hBridge23 : ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH3) = N3.frac (884958992564610984293314937421768032047449416294940057697345891688825) (181182098930710111836776141621504161785922872658849771470040601956724982339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181182098930710111836776141621504161785922872658849771470040601956724982339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (905910494653550559183880708107520808929614363294248857350203009783624911695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 181182098930710111836776141621504161785922872658849771470040601956724982339 + (884958992564610984293314937421768032047449416294940057697345891688825 : Int) * 5) * (905910494653550559183880708107520808929614363294248857350203009783624911695 : Int) = (181186523725672934891697608196191270626083109905931246170329088686183426464 : Int) * 5 * 181182098930710111836776141621504161785922872658849771470040601956724982339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH3)) = N3.frac (181186523725672934891697608196191270626083109905931246170329088686183426464) (905910494653550559183880708107520808929614363294248857350203009783624911695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (905910494653550559183880708107520808929614363294248857350203009783624911695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (905910494653550559183880708107520808929614363294248857350203009783624911695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181186523725672934891697608196191270626083109905931246170329088686183426464 : Int) * 905910494653550559183880708107520808929614363294248857350203009783624911695 = (181186523725672934891697608196191270626083109905931246170329088686183426464 : Int) * 905910494653550559183880708107520808929614363294248857350203009783624911695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH3)) = q11EdgeS003G031082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 2 3 q11EdgeS003G031082F00LogH3 q11EdgeS003G031082F00LogH2 q11EdgeS003G031082F00LogH3_exact hBridge32
theorem q11EdgeS003G031082F00LogH1_exact : hsum (q11EdgeS003G031082F00LogY ^ 2) 1 5 = q11EdgeS003G031082F00LogH1 := by
  have hBridge1 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt2 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge6 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge8 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F00LogH1 = N3.frac (73874797747840409092755794246145075653028693248589525750876326167676659369457589142147652610933953) (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F00LogH2 = N3.frac (181186523725672934891697608196191270626083109905931246170329088686183426464) (905910494653550559183880708107520808929614363294248857350203009783624911695) := rfl
  have hInt19 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (905910494653550559183880708107520808929614363294248857350203009783624911695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41820355021263424225 : Int) * (181186523725672934891697608196191270626083109905931246170329088686183426464 : Int) * (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 : Int) = (1515456949455242133778938333123719851795463986466849567294533777337057702086568162613624738080 : Int) * 1223188428551252466551521 * 905910494653550559183880708107520808929614363294248857350203009783624911695 := rfl
  have hBridge23 : ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH2) = N3.frac (1515456949455242133778938333123719851795463986466849567294533777337057702086568162613624738080) (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 + (1515456949455242133778938333123719851795463986466849567294533777337057702086568162613624738080 : Int) * 3) * (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 : Int) = (73874797747840409092755794246145075653028693248589525750876326167676659369457589142147652610933953 : Int) * 3 * 221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH2)) = N3.frac (73874797747840409092755794246145075653028693248589525750876326167676659369457589142147652610933953) (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73874797747840409092755794246145075653028693248589525750876326167676659369457589142147652610933953 : Int) * 221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 = (73874797747840409092755794246145075653028693248589525750876326167676659369457589142147652610933953 : Int) * 221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH2)) = q11EdgeS003G031082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 1 4 q11EdgeS003G031082F00LogH2 q11EdgeS003G031082F00LogH1 q11EdgeS003G031082F00LogH2_exact hBridge32
theorem q11EdgeS003G031082F00LogH0_exact : hsum (q11EdgeS003G031082F00LogY ^ 2) 0 6 = q11EdgeS003G031082F00LogH0 := by
  have hBridge1 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt2 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge6 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge8 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F00LogH0 = N3.frac (271085921702222859622775624368909284365445302270838204830067716762060865072457082078825802128192532129094252443451751429924) (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F00LogH1 = N3.frac (73874797747840409092755794246145075653028693248589525750876326167676659369457589142147652610933953) (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619) := rfl
  have hInt19 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41820355021263424225 : Int) * (73874797747840409092755794246145075653028693248589525750876326167676659369457589142147652610933953 : Int) * (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 : Int) = (3089470268938717555652680439817558272694113591347185226825441990360472408857569826172358020681174161067532516095211425 : Int) * 1223188428551252466551521 * 221619846872672861551866045923435855799530693353809176703927094901697966935266507721955116958587619 := rfl
  have hBridge23 : ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH1) = N3.frac (3089470268938717555652680439817558272694113591347185226825441990360472408857569826172358020681174161067532516095211425) (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 + (3089470268938717555652680439817558272694113591347185226825441990360472408857569826172358020681174161067532516095211425 : Int) * 1) * (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 : Int) = (271085921702222859622775624368909284365445302270838204830067716762060865072457082078825802128192532129094252443451751429924 : Int) * 1 * 271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH1)) = N3.frac (271085921702222859622775624368909284365445302270838204830067716762060865072457082078825802128192532129094252443451751429924) (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271085921702222859622775624368909284365445302270838204830067716762060865072457082078825802128192532129094252443451751429924 : Int) * 271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 = (271085921702222859622775624368909284365445302270838204830067716762060865072457082078825802128192532129094252443451751429924 : Int) * 271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082F00LogY ^ 2) * q11EdgeS003G031082F00LogH1)) = q11EdgeS003G031082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 0 5 q11EdgeS003G031082F00LogH1 q11EdgeS003G031082F00LogH0 q11EdgeS003G031082F00LogH1_exact hBridge32
theorem q11EdgeS003G031082F00LogP0_exact : (q11EdgeS003G031082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082F00LogP0 := by
  have hBridge1 : q11EdgeS003G031082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082F00LogP1_exact : (q11EdgeS003G031082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082F00LogP1 := by
  have hBridge1 : q11EdgeS003G031082F00LogP1 = N3.frac (41820355021263424225) (1223188428551252466551521) := rfl
  have hBridge2 : q11EdgeS003G031082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt4 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge8 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge10 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (41820355021263424225 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1 * 1223188428551252466551521 := rfl
  have hBridge15 : (q11EdgeS003G031082F00LogP0 * (q11EdgeS003G031082F00LogY ^ 2)) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41820355021263424225 : Int) * 1223188428551252466551521 = (41820355021263424225 : Int) * 1223188428551252466551521 := rfl
  have hBridge19 : (q11EdgeS003G031082F00LogP0 * (q11EdgeS003G031082F00LogY ^ 2)) = q11EdgeS003G031082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 0 q11EdgeS003G031082F00LogP0 q11EdgeS003G031082F00LogP1 q11EdgeS003G031082F00LogP0_exact hBridge19
theorem q11EdgeS003G031082F00LogP2_exact : (q11EdgeS003G031082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082F00LogP2 := by
  have hBridge1 : q11EdgeS003G031082F00LogP2 = N3.frac (1748942094104512899662332959772316850625) (1496189931741682460288434387877111778905747413441) := rfl
  have hBridge2 : q11EdgeS003G031082F00LogP1 = N3.frac (41820355021263424225) (1223188428551252466551521) := rfl
  have hBridge3 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt4 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge8 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge10 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge9.trans hBridge8
  have hInt11 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1496189931741682460288434387877111778905747413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41820355021263424225 : Int) * (41820355021263424225 : Int) * (1496189931741682460288434387877111778905747413441 : Int) = (1748942094104512899662332959772316850625 : Int) * 1223188428551252466551521 * 1223188428551252466551521 := rfl
  have hBridge15 : (q11EdgeS003G031082F00LogP1 * (q11EdgeS003G031082F00LogY ^ 2)) = N3.frac (1748942094104512899662332959772316850625) (1496189931741682460288434387877111778905747413441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1496189931741682460288434387877111778905747413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1496189931741682460288434387877111778905747413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1748942094104512899662332959772316850625 : Int) * 1496189931741682460288434387877111778905747413441 = (1748942094104512899662332959772316850625 : Int) * 1496189931741682460288434387877111778905747413441 := rfl
  have hBridge19 : (q11EdgeS003G031082F00LogP1 * (q11EdgeS003G031082F00LogY ^ 2)) = q11EdgeS003G031082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 1 q11EdgeS003G031082F00LogP1 q11EdgeS003G031082F00LogP2 q11EdgeS003G031082F00LogP1_exact hBridge19
theorem q11EdgeS003G031082F00LogP3_exact : (q11EdgeS003G031082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082F00LogP3 := by
  have hBridge1 : q11EdgeS003G031082F00LogP3 = N3.frac (73141379287082634257862273778384054842458104480955331390625) (1830122211421314260977536784055597593797200733927775469394349514714393761) := rfl
  have hBridge2 : q11EdgeS003G031082F00LogP2 = N3.frac (1748942094104512899662332959772316850625) (1496189931741682460288434387877111778905747413441) := rfl
  have hBridge3 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt4 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge8 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge10 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge9.trans hBridge8
  have hInt11 : (1496189931741682460288434387877111778905747413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1830122211421314260977536784055597593797200733927775469394349514714393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1748942094104512899662332959772316850625 : Int) * (41820355021263424225 : Int) * (1830122211421314260977536784055597593797200733927775469394349514714393761 : Int) = (73141379287082634257862273778384054842458104480955331390625 : Int) * 1496189931741682460288434387877111778905747413441 * 1223188428551252466551521 := rfl
  have hBridge15 : (q11EdgeS003G031082F00LogP2 * (q11EdgeS003G031082F00LogY ^ 2)) = N3.frac (73141379287082634257862273778384054842458104480955331390625) (1830122211421314260977536784055597593797200733927775469394349514714393761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1830122211421314260977536784055597593797200733927775469394349514714393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1830122211421314260977536784055597593797200733927775469394349514714393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73141379287082634257862273778384054842458104480955331390625 : Int) * 1830122211421314260977536784055597593797200733927775469394349514714393761 = (73141379287082634257862273778384054842458104480955331390625 : Int) * 1830122211421314260977536784055597593797200733927775469394349514714393761 := rfl
  have hBridge19 : (q11EdgeS003G031082F00LogP2 * (q11EdgeS003G031082F00LogY ^ 2)) = q11EdgeS003G031082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 2 q11EdgeS003G031082F00LogP2 q11EdgeS003G031082F00LogP3 q11EdgeS003G031082F00LogP2_exact hBridge19
theorem q11EdgeS003G031082F00LogP4_exact : (q11EdgeS003G031082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082F00LogP4 := by
  have hBridge1 : q11EdgeS003G031082F00LogP4 = N3.frac (3058798448530678855181827945374656068823940795111494915266507816509318562890625) (2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481) := rfl
  have hBridge2 : q11EdgeS003G031082F00LogP3 = N3.frac (73141379287082634257862273778384054842458104480955331390625) (1830122211421314260977536784055597593797200733927775469394349514714393761) := rfl
  have hBridge3 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt4 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge8 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge10 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge9.trans hBridge8
  have hInt11 : (1830122211421314260977536784055597593797200733927775469394349514714393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73141379287082634257862273778384054842458104480955331390625 : Int) * (41820355021263424225 : Int) * (2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481 : Int) = (3058798448530678855181827945374656068823940795111494915266507816509318562890625 : Int) * 1830122211421314260977536784055597593797200733927775469394349514714393761 * 1223188428551252466551521 := rfl
  have hBridge15 : (q11EdgeS003G031082F00LogP3 * (q11EdgeS003G031082F00LogY ^ 2)) = N3.frac (3058798448530678855181827945374656068823940795111494915266507816509318562890625) (2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3058798448530678855181827945374656068823940795111494915266507816509318562890625 : Int) * 2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481 = (3058798448530678855181827945374656068823940795111494915266507816509318562890625 : Int) * 2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481 := rfl
  have hBridge19 : (q11EdgeS003G031082F00LogP3 * (q11EdgeS003G031082F00LogY ^ 2)) = q11EdgeS003G031082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 3 q11EdgeS003G031082F00LogP3 q11EdgeS003G031082F00LogP4 q11EdgeS003G031082F00LogP3_exact hBridge19
theorem q11EdgeS003G031082F00LogP5_exact : (q11EdgeS003G031082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082F00LogP5 := by
  have hBridge1 : q11EdgeS003G031082F00LogP5 = N3.frac (127920037056042747144577286649457271914583075105419231899879799053936747744891862940285701650390625) (2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601) := rfl
  have hBridge2 : q11EdgeS003G031082F00LogP4 = N3.frac (3058798448530678855181827945374656068823940795111494915266507816509318562890625) (2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481) := rfl
  have hBridge3 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt4 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge8 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge10 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge9.trans hBridge8
  have hInt11 : (2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3058798448530678855181827945374656068823940795111494915266507816509318562890625 : Int) * (41820355021263424225 : Int) * (2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601 : Int) = (127920037056042747144577286649457271914583075105419231899879799053936747744891862940285701650390625 : Int) * 2238584311845180419715818645691271270702330235897062390948758534360585524598651593151061787460481 * 1223188428551252466551521 := rfl
  have hBridge15 : (q11EdgeS003G031082F00LogP4 * (q11EdgeS003G031082F00LogY ^ 2)) = N3.frac (127920037056042747144577286649457271914583075105419231899879799053936747744891862940285701650390625) (2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127920037056042747144577286649457271914583075105419231899879799053936747744891862940285701650390625 : Int) * 2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601 = (127920037056042747144577286649457271914583075105419231899879799053936747744891862940285701650390625 : Int) * 2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601 := rfl
  have hBridge19 : (q11EdgeS003G031082F00LogP4 * (q11EdgeS003G031082F00LogY ^ 2)) = q11EdgeS003G031082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 4 q11EdgeS003G031082F00LogP4 q11EdgeS003G031082F00LogP5 q11EdgeS003G031082F00LogP4_exact hBridge19
theorem q11EdgeS003G031082F00LogP6_exact : (q11EdgeS003G031082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082F00LogP6 := by
  have hBridge1 : q11EdgeS003G031082F00LogP6 = N3.frac (5349661364016880595561815484886617923126232716631252591851863378125095832028437868390539602893272543065913496337890625) (3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121) := rfl
  have hBridge2 : q11EdgeS003G031082F00LogP5 = N3.frac (127920037056042747144577286649457271914583075105419231899879799053936747744891862940285701650390625) (2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601) := rfl
  have hBridge3 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hInt4 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge8 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge10 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge9.trans hBridge8
  have hInt11 : (2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127920037056042747144577286649457271914583075105419231899879799053936747744891862940285701650390625 : Int) * (41820355021263424225 : Int) * (3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121 : Int) = (5349661364016880595561815484886617923126232716631252591851863378125095832028437868390539602893272543065913496337890625 : Int) * 2738210426585393140456767390792620876840127355123705632776170619394651561616648732414137674446180312676092776878137941601 * 1223188428551252466551521 := rfl
  have hBridge15 : (q11EdgeS003G031082F00LogP5 * (q11EdgeS003G031082F00LogY ^ 2)) = N3.frac (5349661364016880595561815484886617923126232716631252591851863378125095832028437868390539602893272543065913496337890625) (3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5349661364016880595561815484886617923126232716631252591851863378125095832028437868390539602893272543065913496337890625 : Int) * 3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121 = (5349661364016880595561815484886617923126232716631252591851863378125095832028437868390539602893272543065913496337890625 : Int) * 3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121 := rfl
  have hBridge19 : (q11EdgeS003G031082F00LogP5 * (q11EdgeS003G031082F00LogY ^ 2)) = q11EdgeS003G031082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00LogY ^ 2) 5 q11EdgeS003G031082F00LogP5 q11EdgeS003G031082F00LogP6 q11EdgeS003G031082F00LogP5_exact hBridge19
def q11EdgeS003G031082F00LogPositive : QI := ⟨((1149614203393 : Rat) / 549755813888), ((574807101697 : Rat) / 274877906944)⟩
theorem q11EdgeS003G031082F00LogPositive_exact : logPos q11EdgeS003G031082F00LogArgument q11EdgeS003G031082F00LogK = q11EdgeS003G031082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082F00LogArgument q11EdgeS003G031082F00LogK q11EdgeS003G031082F00LogDown q11EdgeS003G031082F00LogUp q11EdgeS003G031082F00LogY q11EdgeS003G031082F00LogH0 q11EdgeS003G031082F00LogP6 q11EdgeS003G031082F00LogPositive
    q11EdgeS003G031082F00LogDown_exact q11EdgeS003G031082F00LogUp_exact q11EdgeS003G031082F00LogY_exact q11EdgeS003G031082F00LogH0_exact q11EdgeS003G031082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F00LogDown = N3.frac (556222679823) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G031082F00LogUp = N3.frac (1112445359647) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082F00LogY = N3.frac (6466865935) (1105978493711) := rfl
  have hBridge7 : q11EdgeS003G031082F00LogH0 = N3.frac (271085921702222859622775624368909284365445302270838204830067716762060865072457082078825802128192532129094252443451751429924) (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499) := rfl
  have hBridge8 : q11EdgeS003G031082F00LogP6 = N3.frac (5349661364016880595561815484886617923126232716631252591851863378125095832028437868390539602893272543065913496337890625) (3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (556222679823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556222679822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1105978493711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1105978493710 rfl
  have hInt15 : (0 : Int) * 1105978493711 ≤ (6466865935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6466865935 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G031082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6466865935 : Int) * (271085921702222859622775624368909284365445302270838204830067716762060865072457082078825802128192532129094252443451751429924 : Int) * (299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789 : Int) = (1753076312514182224672814635379655324168126316361061730712117381271799908733704010845057564581858789147032643530848645138263055238940 : Int) * 1105978493711 * 271082832231953920905219971688469466807172608157246857644840891320070504600048224508999629770171850954933184910935656218499 := rfl
  have hBridge21 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0) = N3.frac (1753076312514182224672814635379655324168126316361061730712117381271799908733704010845057564581858789147032643530848645138263055238940) (299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1753076312514182224672814635379655324168126316361061730712117381271799908733704010845057564581858789147032643530848645138263055238940 : Int) * (299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789 : Int) = (3506152625028364449345629270759310648336252632722123461424234762543599817467408021690115129163717578294065287061697290276526110477880 : Int) * 1 * 299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0)) = N3.frac (3506152625028364449345629270759310648336252632722123461424234762543599817467408021690115129163717578294065287061697290276526110477880) (299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3704306091432648630534055753428951695079381305863465182090437038706600209793345012910037639330557257482000867897348701749052749977286780840216437366143214031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6466865935 : Int) * (5349661364016880595561815484886617923126232716631252591851863378125095832028437868390539602893272543065913496337890625 : Int) * (3704306091432648630534055753428951695079381305863465182090437038706600209793345012910037639330557257482000867897348701749052749977286780840216437366143214031 : Int) = (34595542838746399888401216745968776784425483060065155342627273846271206404755186802358793834218931649423776449124252132568359375 : Int) * 1105978493711 * 3349347308737641694829586987642367605122731747932102789371973759948265889534009198360927891294842319118558102923303311080375679420322753755725121 := rfl
  have hBridge31 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) = N3.frac (34595542838746399888401216745968776784425483060065155342627273846271206404755186802358793834218931649423776449124252132568359375) (3704306091432648630534055753428951695079381305863465182090437038706600209793345012910037639330557257482000867897348701749052749977286780840216437366143214031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1105978493711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6466865935 : Int) * (6466865935 : Int) * (1223188428551252466551521 : Int) = (41820355021263424225 : Int) * 1105978493711 * 1105978493711 := rfl
  have hBridge36 : (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) = N3.frac (41820355021263424225) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G031082F00LogY ^ 2) = (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogY) := pow_two q11EdgeS003G031082F00LogY
  have hBridge38 : (q11EdgeS003G031082F00LogY ^ 2) = N3.frac (41820355021263424225) (1223188428551252466551521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1223188428551252466551521 - (41820355021263424225 : Int) * 1) * (1223188428551252466551521 : Int) = (1223146608196231203127296 : Int) * 1 * 1223188428551252466551521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2)) = N3.frac (1223146608196231203127296) (1223188428551252466551521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3704306091432648630534055753428951695079381305863465182090437038706600209793345012910037639330557257482000867897348701749052749977286780840216437366143214031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1223188428551252466551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3704179442592424868565436684850715213798763515617954355399942810026461628862603966122653055187597152945657805412137823073973585108384319243134658726965805056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1223146608196231203127296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (34595542838746399888401216745968776784425483060065155342627273846271206404755186802358793834218931649423776449124252132568359375 : Int) * 1223188428551252466551521 * (3704179442592424868565436684850715213798763515617954355399942810026461628862603966122653055187597152945657805412137823073973585108384319243134658726965805056 : Int) = (34595542838746399888401216745968776784425483060065155342627273846271206404755186802358793834218931649423776449124252132568359375 : Int) * 3704306091432648630534055753428951695079381305863465182090437038706600209793345012910037639330557257482000867897348701749052749977286780840216437366143214031 * (1223146608196231203127296 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2))) = N3.frac (34595542838746399888401216745968776784425483060065155342627273846271206404755186802358793834218931649423776449124252132568359375) (3704179442592424868565436684850715213798763515617954355399942810026461628862603966122653055187597152945657805412137823073973585108384319243134658726965805056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3704179442592424868565436684850715213798763515617954355399942810026461628862603966122653055187597152945657805412137823073973585108384319243134658726965805056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1852089721296212434282718342425357606899381757808977177699971405013230814431301983061326527593798576472828902706068911536986792554192159621567329363482902528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (34595542838746399888401216745968776784425483060065155342627273846271206404755186802358793834218931649423776449124252132568359375 : Int) * (1852089721296212434282718342425357606899381757808977177699971405013230814431301983061326527593798576472828902706068911536986792554192159621567329363482902528 : Int) = (34595542838746399888401216745968776784425483060065155342627273846271206404755186802358793834218931649423776449124252132568359375 : Int) * 1 * 3704179442592424868565436684850715213798763515617954355399942810026461628862603966122653055187597152945657805412137823073973585108384319243134658726965805056 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2)))) = N3.frac (34595542838746399888401216745968776784425483060065155342627273846271206404755186802358793834218931649423776449124252132568359375) (1852089721296212434282718342425357606899381757808977177699971405013230814431301983061326527593798576472828902706068911536986792554192159621567329363482902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G031082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G031082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G031082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G031082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1112445359647 : Int) * 549755813888 - (556222679823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G031082F00LogUp - q11EdgeS003G031082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1112445359646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (556222679823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1112445359646 : Int) = (1 : Int) * 1099511627776 * (556222679823 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G031082F00LogUp - q11EdgeS003G031082F00LogDown) / q11EdgeS003G031082F00LogDown) = N3.frac (1) (1112445359646) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1852089721296212434282718342425357606899381757808977177699971405013230814431301983061326527593798576472828902706068911536986792554192159621567329363482902528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3506152625028364449345629270759310648336252632722123461424234762543599817467408021690115129163717578294065287061697290276526110477880 : Int) * 1852089721296212434282718342425357606899381757808977177699971405013230814431301983061326527593798576472828902706068911536986792554192159621567329363482902528 - (34595542838746399888401216745968776784425483060065155342627273846271206404755186802358793834218931649423776449124252132568359375 : Int) * 299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789) * (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 : Int) = (714756448520292737993689554146330499565999091477667368936340810361573505317597972484502416259469453492032495892655976672725726123858863947910673800082842705 : Int) * 299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789 * 1852089721296212434282718342425357606899381757808977177699971405013230814431301983061326527593798576472828902706068911536986792554192159621567329363482902528 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2))))) = N3.frac (714756448520292737993689554146330499565999091477667368936340810361573505317597972484502416259469453492032495892655976672725726123858863947910673800082842705) (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G031082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((714756448520292737993689554146330499565999091477667368936340810361573505317597972484502416259469453492032495892655976672725726123858863947910673800082842705 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424) * (29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000 : Int) = (60943633330398665785196249870126900031592959937083831340843013946749964271196296029627617175307550441911430528465191249367887565108275138078398752466303622825505066454978437 : Int) * 61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2))))) + ((q11EdgeS003G031082F00LogK : Rat) * L2.lo)) = N3.frac (60943633330398665785196249870126900031592959937083831340843013946749964271196296029627617175307550441911430528465191249367887565108275138078398752466303622825505066454978437) (29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1852089721296212434282718342425357606899381757808977177699971405013230814431301983061326527593798576472828902706068911536986792554192159621567329363482902528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3506152625028364449345629270759310648336252632722123461424234762543599817467408021690115129163717578294065287061697290276526110477880 : Int) * 1852089721296212434282718342425357606899381757808977177699971405013230814431301983061326527593798576472828902706068911536986792554192159621567329363482902528 + (34595542838746399888401216745968776784425483060065155342627273846271206404755186802358793834218931649423776449124252132568359375 : Int) * 299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789) * (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 : Int) = (714756448520292737993689556429636326923261484112147674170280078133655387281898225097902490113369076205874824848336369731175214985828109590111314549594561455 : Int) * 299811782462808117605115617885127526246412073660531111046829173992430231059881031840423363096671336836749800792444450756176854313359789 * 1852089721296212434282718342425357606899381757808977177699971405013230814431301983061326527593798576472828902706068911536986792554192159621567329363482902528 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2))))) = N3.frac (714756448520292737993689556429636326923261484112147674170280078133655387281898225097902490113369076205874824848336369731175214985828109590111314549594561455) (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1112445359646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((714756448520292737993689556429636326923261484112147674170280078133655387281898225097902490113369076205874824848336369731175214985828109590111314549594561455 : Int) * 1112445359646 + (1 : Int) * 61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424) * (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 : Int) = (714756448575233828154040583690960846224187581606237124568638440925620214025201973107029421287997472378441723117112497105599270447991824118880885947416877999 : Int) * 61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 * 1112445359646 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2))))) + ((q11EdgeS003G031082F00LogUp - q11EdgeS003G031082F00LogDown) / q11EdgeS003G031082F00LogDown)) = N3.frac (714756448575233828154040583690960846224187581606237124568638440925620214025201973107029421287997472378441723117112497105599270447991824118880885947416877999) (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G031082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((714756448575233828154040583690960846224187581606237124568638440925620214025201973107029421287997472378441723117112497105599270447991824118880885947416877999 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424) * (29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000 : Int) = (60943633330424863738584324703020727173188885080339389430440399555703027973445775881216265425723937482626400427383458775757812380139342882530461313792425458103317626349056123 : Int) * 61118960802775010331329705300036801027679598007696246864099056365436616876232965441023775410595353023603353789300274080720564154288341267511721868994935783424 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2))))) + ((q11EdgeS003G031082F00LogUp - q11EdgeS003G031082F00LogDown) / q11EdgeS003G031082F00LogDown)) + ((q11EdgeS003G031082F00LogK : Rat) * L2.hi)) = N3.frac (60943633330424863738584324703020727173188885080339389430440399555703027973445775881216265425723937482626400427383458775757812380139342882530461313792425458103317626349056123) (29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2299228406786 : Int) * 29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000 ≤ (60943633330398665785196249870126900031592959937083831340843013946749964271196296029627617175307550441911430528465191249367887565108275138078398752466303622825505066454978437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 985130127045052212012279976635074658143694389750061864977660180509284613009081504078244083458406850276783674154731886246475558566085824625978272253792027248395084850266112 rfl
  have hInt114 : (60943633330398665785196249870126900031592959937083831340843013946749964271196296029627617175307550441911430528465191249367887565108275138078398752466303622825505066454978437 : Int) * 1099511627776 < ((2299228406786 : Int)+1) * 29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28158661454478371140863289033163357228376499667569696962279046231537442031617996285716570698968118753782127548923172853476999017567804931748248235407519972751604915149733887 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2))))) + ((q11EdgeS003G031082F00LogK : Rat) * L2.lo))) = N3.frac (2299228406786) 1099511627776 := root129_rdn_cert (2299228406786 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2299228406788 : Int)-1) * 29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000 < (60943633330424863738584324703020727173188885080339389430440399555703027973445775881216265425723937482626400427383458775757812380139342882530461313792425458103317626349056123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646292919643562601127780005341535481188163384976606411661024211009142437931541093099614222380021656684381973904097407588008696248295072523796060196708933003245760909672447 rfl
  have hInt118 : (60943633330424863738584324703020727173188885080339389430440399555703027973445775881216265425723937482626400427383458775757812380139342882530461313792425458103317626349056123 : Int) * 1099511627776 ≤ (2299228406788 : Int) * 29143791581523423352875569009798431886520194057319758827256706412046726644627077789794814782426525604058911223077904739723474576133890756374226507661312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28497498661879860751747789004456896405332030672343152415595682201037584206695536696695200560046503947374529249173807332135465879885595683850430447464603066996754239090327552 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2))))) + ((q11EdgeS003G031082F00LogUp - q11EdgeS003G031082F00LogDown) / q11EdgeS003G031082F00LogDown)) + ((q11EdgeS003G031082F00LogK : Rat) * L2.hi))) = N3.frac (2299228406788) 1099511627776 := root129_rup_cert (2299228406788 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G031082F00LogPositive.lo = N3.frac (1149614203393) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G031082F00LogPositive.hi = N3.frac (574807101697) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2299228406786 : Int) * 549755813888 = (1149614203393 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2))))) + ((q11EdgeS003G031082F00LogK : Rat) * L2.lo))) = q11EdgeS003G031082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2299228406788 : Int) * 274877906944 = (574807101697 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082F00LogY * q11EdgeS003G031082F00LogP6) / ((1 : Rat) - (q11EdgeS003G031082F00LogY ^ 2))))) + ((q11EdgeS003G031082F00LogUp - q11EdgeS003G031082F00LogDown) / q11EdgeS003G031082F00LogDown)) + ((q11EdgeS003G031082F00LogK : Rat) * L2.hi))) = q11EdgeS003G031082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G031082F00LogValue : QI := ⟨((1149614203393 : Rat) / 549755813888), ((574807101697 : Rat) / 274877906944)⟩
theorem q11EdgeS003G031082F00LogValue_exact : logI q11EdgeS003G031082F00LogArgument = q11EdgeS003G031082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082F00LogArgument q11EdgeS003G031082F00LogK q11EdgeS003G031082F00LogPositive q11EdgeS003G031082F00LogValue q11EdgeS003G031082F00LogK_exact q11EdgeS003G031082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F00LogArgument = N3.frac (13634571419080774595261520932981232349248841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (13634571419080774595261520932981232349248841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13634571419080774595261520932981232349248840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082F00LogPositive.lo = N3.frac (1149614203393) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G031082F00LogPositive.hi = N3.frac (574807101697) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G031082F00LogValue.lo = N3.frac (1149614203393) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G031082F00LogValue.hi = N3.frac (574807101697) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1149614203393 : Int) * 549755813888 = (1149614203393 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G031082F00LogPositive.lo = q11EdgeS003G031082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (574807101697 : Int) * 274877906944 = (574807101697 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G031082F00LogPositive.hi = q11EdgeS003G031082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082F00AtanMagnitude : Rat := ((3649750285643602600221 : Rat) / 560262680825000000000)
def q11EdgeS003G031082F00AtanReduced : Rat := ((560262680825000000000 : Rat) / 3649750285643602600221)
def q11EdgeS003G031082F00AtanRatio : Rat := ((-1408699562343602600221 : Rat) / 15159263823399410400884)
def q11EdgeS003G031082F00AtanDown : Rat := ((-102173929215 : Rat) / 1099511627776)
def q11EdgeS003G031082F00AtanUp : Rat := ((-51086964607 : Rat) / 549755813888)
def q11EdgeS003G031082F00AtanIndex : Nat := 1
theorem q11EdgeS003G031082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082F00AtanArgument = q11EdgeS003G031082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082F00AtanArgument = N3.frac (3649750285643602600221) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (3649750285643602600221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3649750285643602600221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082F00AtanMagnitude = N3.frac (3649750285643602600221) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3649750285643602600221 : Int) * 560262680825000000000 = (3649750285643602600221 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082F00AtanArgument = q11EdgeS003G031082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082F00AtanMagnitude = q11EdgeS003G031082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G031082F00AtanMagnitude = N3.frac (3649750285643602600221) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (1 : Int) * 560262680825000000000 < (3649750285643602600221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3089487604818602600220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3649750285643602600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3649750285643602600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 560262680825000000000 * (3649750285643602600221 : Int) = (560262680825000000000 : Int) * 1 * (3649750285643602600221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082F00AtanMagnitude) = N3.frac (560262680825000000000) (3649750285643602600221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082F00AtanReduced = N3.frac (560262680825000000000) (3649750285643602600221) := rfl
  have hInt14 : (3649750285643602600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3649750285643602600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560262680825000000000 : Int) * 3649750285643602600221 = (560262680825000000000 : Int) * 3649750285643602600221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082F00AtanMagnitude) = q11EdgeS003G031082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082F00AtanIndex_exact : atIdx q11EdgeS003G031082F00AtanReduced = q11EdgeS003G031082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G031082F00AtanReduced = N3.frac (560262680825000000000) (3649750285643602600221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3649750285643602600221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3649750285643602600220 rfl
  have hInt12 : (1 : Int) * 3649750285643602600221 ≤ (560262680825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 832351160956397399779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3649750285643602600221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3649750285643602600220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (560262680825000000000 : Int) * 8 < (3 : Int) * 3649750285643602600221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6467149410330807800662 rfl
  have hBridge25 : q11EdgeS003G031082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G031082F00AtanIndex]
theorem q11EdgeS003G031082F00AtanRatio_exact : (q11EdgeS003G031082F00AtanReduced - (q11EdgeS003G031082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082F00AtanReduced * ((q11EdgeS003G031082F00AtanIndex : Rat) / 4)) = q11EdgeS003G031082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G031082F00AtanReduced = N3.frac (560262680825000000000) (3649750285643602600221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G031082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G031082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3649750285643602600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14599001142574410400884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((560262680825000000000 : Int) * 4 - (1 : Int) * 3649750285643602600221) * (14599001142574410400884 : Int) = (-1408699562343602600221 : Int) * 3649750285643602600221 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082F00AtanReduced - ((q11EdgeS003G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1408699562343602600221) (14599001142574410400884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3649750285643602600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3649750285643602600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560262680825000000000 : Int) * (1 : Int) * (3649750285643602600221 : Int) = (140065670206250000000 : Int) * 3649750285643602600221 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082F00AtanReduced * ((q11EdgeS003G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (140065670206250000000) (3649750285643602600221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3649750285643602600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3649750285643602600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3649750285643602600221 + (140065670206250000000 : Int) * 1) * (3649750285643602600221 : Int) = (3789815955849852600221 : Int) * 1 * 3649750285643602600221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082F00AtanReduced * ((q11EdgeS003G031082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3789815955849852600221) (3649750285643602600221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14599001142574410400884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3649750285643602600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15159263823399410400884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3789815955849852600221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1408699562343602600221 : Int) * 3649750285643602600221 * (15159263823399410400884 : Int) = (-1408699562343602600221 : Int) * 14599001142574410400884 * (3789815955849852600221 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082F00AtanReduced - ((q11EdgeS003G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082F00AtanReduced * ((q11EdgeS003G031082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1408699562343602600221) (15159263823399410400884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082F00AtanRatio = N3.frac (-1408699562343602600221) (15159263823399410400884) := rfl
  have hInt35 : (15159263823399410400884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15159263823399410400884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1408699562343602600221 : Int) * 15159263823399410400884 = (-1408699562343602600221 : Int) * 15159263823399410400884 := rfl
  have hBridge38 : ((q11EdgeS003G031082F00AtanReduced - ((q11EdgeS003G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082F00AtanReduced * ((q11EdgeS003G031082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082F00AtanDown_exact : rdn q11EdgeS003G031082F00AtanRatio = q11EdgeS003G031082F00AtanDown := by
  have hBridge1 : q11EdgeS003G031082F00AtanRatio = N3.frac (-1408699562343602600221) (15159263823399410400884) := rfl
  have hInt2 : 0 < (15159263823399410400884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-102173929215 : Int) * 15159263823399410400884 ≤ (-1408699562343602600221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3768330583598702087564 rfl
  have hInt4 : (-1408699562343602600221 : Int) * 1099511627776 < ((-102173929215 : Int)+1) * 15159263823399410400884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11390933239800708313319 rfl
  have hBridge5 : (rdn q11EdgeS003G031082F00AtanRatio) = N3.frac (-102173929215) 1099511627776 := root129_rdn_cert (-102173929215 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102173929215 : Int) * 1099511627776 = (-102173929215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082F00AtanRatio) = q11EdgeS003G031082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082F00AtanUp_exact : rup q11EdgeS003G031082F00AtanRatio = q11EdgeS003G031082F00AtanUp := by
  have hBridge1 : q11EdgeS003G031082F00AtanRatio = N3.frac (-1408699562343602600221) (15159263823399410400884) := rfl
  have hInt2 : 0 < (15159263823399410400884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-102173929214 : Int)-1) * 15159263823399410400884 < (-1408699562343602600221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3768330583598702087563 rfl
  have hInt4 : (-1408699562343602600221 : Int) * 1099511627776 ≤ (-102173929214 : Int) * 15159263823399410400884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11390933239800708313320 rfl
  have hBridge5 : (rup q11EdgeS003G031082F00AtanRatio) = N3.frac (-102173929214) 1099511627776 := root129_rup_cert (-102173929214 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082F00AtanUp = N3.frac (-51086964607) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102173929214 : Int) * 549755813888 = (-51086964607 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082F00AtanRatio) = q11EdgeS003G031082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082F00AtanH0 : Rat := ((198263855500023977715532091112831542033608928070480514289568367065146301841050843742711430588494711503498725026775097629177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G031082F00AtanH1 : Rat := ((163624062972576296167120752294582060936842654782593066544437299999103615801910159649817358933108757 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G031082F00AtanH2 : Rat := ((135213665263312727303789275566470550333425173272559213546540958096352742877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G031082F00AtanH3 : Rat := ((15969304689632008566628815148485480892032094690311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G031082F00AtanH4 : Rat := ((13204228409459834447121911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G031082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082F00AtanP1 : Rat := ((10439511811231830516225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G031082F00AtanP2 : Rat := ((108983406856848894545615974655203149988250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G031082F00AtanP3 : Rat := ((1137733563110358100322833929582600675121669173559654120078428890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G031082F00AtanP4 : Rat := ((11877382970125458644022130655911554977079318812702108178823574385493544979075547812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G031082F00AtanP5 : Rat := ((123994079803148525491427286358232394214879756667316921680548488708839393736307584937871238811408978303212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G031082F00AtanP6 : Rat := ((1294437660627791198384597504229471416097525207902614279128734384373008441690776272858296717710435354394062909786772340884668212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G031082F00AtanH6_exact : hsum (-q11EdgeS003G031082F00AtanDown ^ 2) 6 0 = q11EdgeS003G031082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge8 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (-10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082F00AtanH5_exact : hsum (-q11EdgeS003G031082F00AtanDown ^ 2) 5 1 = q11EdgeS003G031082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge8 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (-10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10439511811231830516225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH6)) = q11EdgeS003G031082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F00AtanDown ^ 2) 5 0 q11EdgeS003G031082F00AtanH6 q11EdgeS003G031082F00AtanH5 q11EdgeS003G031082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1740ec39fb587087 : q11EdgeS003G031082F00AtanH4 = N3.frac (13204228409459834447121911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanH4_exact : hsum (-q11EdgeS003G031082F00AtanDown ^ 2) 4 2 = q11EdgeS003G031082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge8 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (-10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F00AtanH4 = N3.frac (13204228409459834447121911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1740ec39fb587087
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10439511811231830516225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10439511811231830516225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH5) = N3.frac (-10439511811231830516225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10439511811231830516225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13204228409459834447121911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH5)) = N3.frac (13204228409459834447121911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13204228409459834447121911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13204228409459834447121911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH5)) = q11EdgeS003G031082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F00AtanDown ^ 2) 4 1 q11EdgeS003G031082F00AtanH5 q11EdgeS003G031082F00AtanH4 q11EdgeS003G031082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c46cfeea38ae139 : q11EdgeS003G031082F00AtanH3 = N3.frac (15969304689632008566628815148485480892032094690311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanH3_exact : hsum (-q11EdgeS003G031082F00AtanDown ^ 2) 3 3 = q11EdgeS003G031082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge8 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (-10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F00AtanH3 = N3.frac (15969304689632008566628815148485480892032094690311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c46cfeea38ae139
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F00AtanH4 = N3.frac (13204228409459834447121911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1740ec39fb587087
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10439511811231830516225 : Int) * (13204228409459834447121911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15316188715417647658816858770518903454737611775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH4) = N3.frac (-15316188715417647658816858770518903454737611775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15316188715417647658816858770518903454737611775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15969304689632008566628815148485480892032094690311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH4)) = N3.frac (15969304689632008566628815148485480892032094690311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15969304689632008566628815148485480892032094690311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15969304689632008566628815148485480892032094690311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH4)) = q11EdgeS003G031082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F00AtanDown ^ 2) 3 2 q11EdgeS003G031082F00AtanH4 q11EdgeS003G031082F00AtanH3 q11EdgeS003G031082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_780f1c4cc6c2044e : q11EdgeS003G031082F00AtanH2 = N3.frac (135213665263312727303789275566470550333425173272559213546540958096352742877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanH2_exact : hsum (-q11EdgeS003G031082F00AtanDown ^ 2) 2 4 = q11EdgeS003G031082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge8 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (-10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F00AtanH2 = N3.frac (135213665263312727303789275566470550333425173272559213546540958096352742877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_780f1c4cc6c2044e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F00AtanH3 = N3.frac (15969304689632008566628815148485480892032094690311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c46cfeea38ae139
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10439511811231830516225 : Int) * (15969304689632008566628815148485480892032094690311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-166711744924573214824926398146835077058217357372689245764543880635795975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH3) = N3.frac (-166711744924573214824926398146835077058217357372689245764543880635795975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-166711744924573214824926398146835077058217357372689245764543880635795975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135213665263312727303789275566470550333425173272559213546540958096352742877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH3)) = N3.frac (135213665263312727303789275566470550333425173272559213546540958096352742877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135213665263312727303789275566470550333425173272559213546540958096352742877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135213665263312727303789275566470550333425173272559213546540958096352742877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH3)) = q11EdgeS003G031082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F00AtanDown ^ 2) 2 3 q11EdgeS003G031082F00AtanH3 q11EdgeS003G031082F00AtanH2 q11EdgeS003G031082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bce8da327146597b : q11EdgeS003G031082F00AtanH1 = N3.frac (163624062972576296167120752294582060936842654782593066544437299999103615801910159649817358933108757) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanH1_exact : hsum (-q11EdgeS003G031082F00AtanDown ^ 2) 1 5 = q11EdgeS003G031082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge8 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (-10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F00AtanH1 = N3.frac (163624062972576296167120752294582060936842654782593066544437299999103615801910159649817358933108757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bce8da327146597b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F00AtanH2 = N3.frac (135213665263312727303789275566470550333425173272559213546540958096352742877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_780f1c4cc6c2044e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10439511811231830516225 : Int) * (135213665263312727303789275566470550333425173272559213546540958096352742877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-282312931111260059098639693491150629188531146289732247161634601069101027733054233983573920335865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH2) = N3.frac (-282312931111260059098639693491150629188531146289732247161634601069101027733054233983573920335865) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-282312931111260059098639693491150629188531146289732247161634601069101027733054233983573920335865 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163624062972576296167120752294582060936842654782593066544437299999103615801910159649817358933108757 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH2)) = N3.frac (163624062972576296167120752294582060936842654782593066544437299999103615801910159649817358933108757) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163624062972576296167120752294582060936842654782593066544437299999103615801910159649817358933108757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163624062972576296167120752294582060936842654782593066544437299999103615801910159649817358933108757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH2)) = q11EdgeS003G031082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F00AtanDown ^ 2) 1 4 q11EdgeS003G031082F00AtanH2 q11EdgeS003G031082F00AtanH1 q11EdgeS003G031082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c6d85f8597b31cee : q11EdgeS003G031082F00AtanH0 = N3.frac (198263855500023977715532091112831542033608928070480514289568367065146301841050843742711430588494711503498725026775097629177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanH0_exact : hsum (-q11EdgeS003G031082F00AtanDown ^ 2) 0 6 = q11EdgeS003G031082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge8 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (-10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F00AtanH0 = N3.frac (198263855500023977715532091112831542033608928070480514289568367065146301841050843742711430588494711503498725026775097629177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c6d85f8597b31cee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F00AtanH1 = N3.frac (163624062972576296167120752294582060936842654782593066544437299999103615801910159649817358933108757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bce8da327146597b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10439511811231830516225 : Int) * (163624062972576296167120752294582060936842654782593066544437299999103615801910159649817358933108757 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-569385112667983687973685131400372289778417977369696198392403388483565054245928243771261614075901517065819215126459360775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH1) = N3.frac (-569385112667983687973685131400372289778417977369696198392403388483565054245928243771261614075901517065819215126459360775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-569385112667983687973685131400372289778417977369696198392403388483565054245928243771261614075901517065819215126459360775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198263855500023977715532091112831542033608928070480514289568367065146301841050843742711430588494711503498725026775097629177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH1)) = N3.frac (198263855500023977715532091112831542033608928070480514289568367065146301841050843742711430588494711503498725026775097629177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198263855500023977715532091112831542033608928070480514289568367065146301841050843742711430588494711503498725026775097629177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198263855500023977715532091112831542033608928070480514289568367065146301841050843742711430588494711503498725026775097629177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082F00AtanDown ^ 2)) * q11EdgeS003G031082F00AtanH1)) = q11EdgeS003G031082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F00AtanDown ^ 2) 0 5 q11EdgeS003G031082F00AtanH1 q11EdgeS003G031082F00AtanH0 q11EdgeS003G031082F00AtanH1_exact hBridge33
theorem q11EdgeS003G031082F00AtanP0_exact : (q11EdgeS003G031082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G031082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1a1d4616a77cb2c8 : q11EdgeS003G031082F00AtanP1 = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanP1_exact : (q11EdgeS003G031082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G031082F00AtanP1 = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a1d4616a77cb2c8
  have hBridge2 : q11EdgeS003G031082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge10 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10439511811231830516225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F00AtanP0 * (q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10439511811231830516225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10439511811231830516225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F00AtanP0 * (q11EdgeS003G031082F00AtanDown ^ 2)) = q11EdgeS003G031082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00AtanDown ^ 2) 0 q11EdgeS003G031082F00AtanP0 q11EdgeS003G031082F00AtanP1 q11EdgeS003G031082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6459e1c86aa6e5a : q11EdgeS003G031082F00AtanP2 = N3.frac (108983406856848894545615974655203149988250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanP2_exact : (q11EdgeS003G031082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G031082F00AtanP2 = N3.frac (108983406856848894545615974655203149988250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6459e1c86aa6e5a
  have hBridge2 : q11EdgeS003G031082F00AtanP1 = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a1d4616a77cb2c8
  have hBridge3 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge10 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10439511811231830516225 : Int) * (10439511811231830516225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (108983406856848894545615974655203149988250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F00AtanP1 * (q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (108983406856848894545615974655203149988250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108983406856848894545615974655203149988250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (108983406856848894545615974655203149988250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F00AtanP1 * (q11EdgeS003G031082F00AtanDown ^ 2)) = q11EdgeS003G031082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00AtanDown ^ 2) 1 q11EdgeS003G031082F00AtanP1 q11EdgeS003G031082F00AtanP2 q11EdgeS003G031082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83ad64c362cdad05 : q11EdgeS003G031082F00AtanP3 = N3.frac (1137733563110358100322833929582600675121669173559654120078428890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanP3_exact : (q11EdgeS003G031082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G031082F00AtanP3 = N3.frac (1137733563110358100322833929582600675121669173559654120078428890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83ad64c362cdad05
  have hBridge2 : q11EdgeS003G031082F00AtanP2 = N3.frac (108983406856848894545615974655203149988250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6459e1c86aa6e5a
  have hBridge3 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge10 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108983406856848894545615974655203149988250625 : Int) * (10439511811231830516225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1137733563110358100322833929582600675121669173559654120078428890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F00AtanP2 * (q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (1137733563110358100322833929582600675121669173559654120078428890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1137733563110358100322833929582600675121669173559654120078428890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1137733563110358100322833929582600675121669173559654120078428890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F00AtanP2 * (q11EdgeS003G031082F00AtanDown ^ 2)) = q11EdgeS003G031082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00AtanDown ^ 2) 2 q11EdgeS003G031082F00AtanP2 q11EdgeS003G031082F00AtanP3 q11EdgeS003G031082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0eb1976250ddb1b0 : q11EdgeS003G031082F00AtanP4 = N3.frac (11877382970125458644022130655911554977079318812702108178823574385493544979075547812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanP4_exact : (q11EdgeS003G031082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G031082F00AtanP4 = N3.frac (11877382970125458644022130655911554977079318812702108178823574385493544979075547812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0eb1976250ddb1b0
  have hBridge2 : q11EdgeS003G031082F00AtanP3 = N3.frac (1137733563110358100322833929582600675121669173559654120078428890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83ad64c362cdad05
  have hBridge3 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge10 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1137733563110358100322833929582600675121669173559654120078428890625 : Int) * (10439511811231830516225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11877382970125458644022130655911554977079318812702108178823574385493544979075547812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F00AtanP3 * (q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (11877382970125458644022130655911554977079318812702108178823574385493544979075547812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11877382970125458644022130655911554977079318812702108178823574385493544979075547812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11877382970125458644022130655911554977079318812702108178823574385493544979075547812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F00AtanP3 * (q11EdgeS003G031082F00AtanDown ^ 2)) = q11EdgeS003G031082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00AtanDown ^ 2) 3 q11EdgeS003G031082F00AtanP3 q11EdgeS003G031082F00AtanP4 q11EdgeS003G031082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a6f0a058892178c : q11EdgeS003G031082F00AtanP5 = N3.frac (123994079803148525491427286358232394214879756667316921680548488708839393736307584937871238811408978303212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanP5_exact : (q11EdgeS003G031082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G031082F00AtanP5 = N3.frac (123994079803148525491427286358232394214879756667316921680548488708839393736307584937871238811408978303212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a6f0a058892178c
  have hBridge2 : q11EdgeS003G031082F00AtanP4 = N3.frac (11877382970125458644022130655911554977079318812702108178823574385493544979075547812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0eb1976250ddb1b0
  have hBridge3 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge10 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11877382970125458644022130655911554977079318812702108178823574385493544979075547812890625 : Int) * (10439511811231830516225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (123994079803148525491427286358232394214879756667316921680548488708839393736307584937871238811408978303212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F00AtanP4 * (q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (123994079803148525491427286358232394214879756667316921680548488708839393736307584937871238811408978303212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123994079803148525491427286358232394214879756667316921680548488708839393736307584937871238811408978303212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (123994079803148525491427286358232394214879756667316921680548488708839393736307584937871238811408978303212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F00AtanP4 * (q11EdgeS003G031082F00AtanDown ^ 2)) = q11EdgeS003G031082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00AtanDown ^ 2) 4 q11EdgeS003G031082F00AtanP4 q11EdgeS003G031082F00AtanP5 q11EdgeS003G031082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1a65fc84745c1fca : q11EdgeS003G031082F00AtanP6 = N3.frac (1294437660627791198384597504229471416097525207902614279128734384373008441690776272858296717710435354394062909786772340884668212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanP6_exact : (q11EdgeS003G031082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G031082F00AtanP6 = N3.frac (1294437660627791198384597504229471416097525207902614279128734384373008441690776272858296717710435354394062909786772340884668212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a65fc84745c1fca
  have hBridge2 : q11EdgeS003G031082F00AtanP5 = N3.frac (123994079803148525491427286358232394214879756667316921680548488708839393736307584937871238811408978303212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a6f0a058892178c
  have hBridge3 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102173929215 : Int) * (-102173929215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10439511811231830516225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F00AtanDown ^ 2) = (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanDown) := pow_two q11EdgeS003G031082F00AtanDown
  have hBridge10 : (q11EdgeS003G031082F00AtanDown ^ 2) = N3.frac (10439511811231830516225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123994079803148525491427286358232394214879756667316921680548488708839393736307584937871238811408978303212890625 : Int) * (10439511811231830516225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1294437660627791198384597504229471416097525207902614279128734384373008441690776272858296717710435354394062909786772340884668212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F00AtanP5 * (q11EdgeS003G031082F00AtanDown ^ 2)) = N3.frac (1294437660627791198384597504229471416097525207902614279128734384373008441690776272858296717710435354394062909786772340884668212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1294437660627791198384597504229471416097525207902614279128734384373008441690776272858296717710435354394062909786772340884668212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1294437660627791198384597504229471416097525207902614279128734384373008441690776272858296717710435354394062909786772340884668212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F00AtanP5 * (q11EdgeS003G031082F00AtanDown ^ 2)) = q11EdgeS003G031082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F00AtanDown ^ 2) 5 q11EdgeS003G031082F00AtanP5 q11EdgeS003G031082F00AtanP6 q11EdgeS003G031082F00AtanP5_exact hBridge19
def q11EdgeS003G031082F00AtanSeries : QI := ⟨((-318365975694223508801370573423259974111189314642379864306494369364902048307288035156411161140747488105260092015351914533950547547061705192837597236521713665715 : Rat) / (1001 * 2 ^ 520)), ((-318365975691078270804090092223570700909453870388285394555458879582916783466638372533384177487214562225371171371970857142762054683926627798351381983459902355789 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G031082F00AtanShifted : QI := ⟨((249547655816123515697669024540040885845550587901416303434912880168893542542392621850752717420220560846763441597381620014100485804502245782878021849017894241571476636506614961 : Rat) / (477313995361328125 * 2 ^ 520)), ((249547655817623282049441401390874785117721764313033079119995408529941627543123861429796922313387093166816352804429641998544515837059709301679412670021582896653409945260299087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G031082F00AtanPositive : QI := ⟨((2323938230677987487947555112816391710096659659457180982867535961100349167366287433304492627431044834776147738973109590713703174769577190187998784216491188674844914469422591153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2323938230679487254307519149663485704398538843085108825431040636181620022002700609532197407149714065169796033586203187851417298729163872784500741222000955526042802418468688719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G031082F00AtanValue : QI := ⟨((1559633278255 : Rat) / 1099511627776), ((1559633278257 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6d6ed6eacb9d7961 : q11EdgeS003G031082F00AtanSeries.lo = N3.frac (-318365975694223508801370573423259974111189314642379864306494369364902048307288035156411161140747488105260092015351914533950547547061705192837597236521713665715) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b3440247c1ebd9d : q11EdgeS003G031082F00AtanSeries.hi = N3.frac (-318365975691078270804090092223570700909453870388285394555458879582916783466638372533384177487214562225371171371970857142762054683926627798351381983459902355789) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanSeries_exact : atser q11EdgeS003G031082F00AtanRatio = q11EdgeS003G031082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082F00AtanRatio q11EdgeS003G031082F00AtanDown q11EdgeS003G031082F00AtanUp q11EdgeS003G031082F00AtanH0 q11EdgeS003G031082F00AtanP6 q11EdgeS003G031082F00AtanSeries
    q11EdgeS003G031082F00AtanDown_exact q11EdgeS003G031082F00AtanUp_exact q11EdgeS003G031082F00AtanH0_exact q11EdgeS003G031082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F00AtanDown = N3.frac (-102173929215) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082F00AtanUp = N3.frac (-51086964607) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G031082F00AtanH0 = N3.frac (198263855500023977715532091112831542033608928070480514289568367065146301841050843742711430588494711503498725026775097629177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c6d85f8597b31cee
  have hBridge7 : q11EdgeS003G031082F00AtanP6 = N3.frac (1294437660627791198384597504229471416097525207902614279128734384373008441690776272858296717710435354394062909786772340884668212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a65fc84745c1fca
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-102173929215 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102173929214 rfl
  have hBridge11 : q11EdgeS003G031082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-102173929215 : Int) * (198263855500023977715532091112831542033608928070480514289568367065146301841050843742711430588494711503498725026775097629177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-20257397137752438329909513283423380553961255767665302598059154349417395537926553089783823381120244446560324955728467804888245116706055 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanH0) = N3.frac (-20257397137752438329909513283423380553961255767665302598059154349417395537926553089783823381120244446560324955728467804888245116706055) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G031082F00AtanDown) = N3.frac (102173929215) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-102173929215) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (102173929215 : Int) * (1294437660627791198384597504229471416097525207902614279128734384373008441690776272858296717710435354394062909786772340884668212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (132257781910214130365547887743407675585214352128919869969147558861464366677910829821425134560812858766692422960810607900869940462647269287109375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G031082F00AtanDown) * q11EdgeS003G031082F00AtanP6) = N3.frac (132257781910214130365547887743407675585214352128919869969147558861464366677910829821425134560812858766692422960810607900869940462647269287109375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (132257781910214130365547887743407675585214352128919869969147558861464366677910829821425134560812858766692422960810607900869940462647269287109375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (132257781910214130365547887743407675585214352128919869969147558861464366677910829821425134560812858766692422960810607900869940462647269287109375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G031082F00AtanDown) * q11EdgeS003G031082F00AtanP6) / (13 : Rat)) = N3.frac (132257781910214130365547887743407675585214352128919869969147558861464366677910829821425134560812858766692422960810607900869940462647269287109375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-20257397137752438329909513283423380553961255767665302598059154349417395537926553089783823381120244446560324955728467804888245116706055 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (132257781910214130365547887743407675585214352128919869969147558861464366677910829821425134560812858766692422960810607900869940462647269287109375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-318365975694223508801370573423259974111189314642379864306494369364902048307288035156411161140747488105260092015351914533950547547061705192837597236521713665715 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanH0) - (((-q11EdgeS003G031082F00AtanDown) * q11EdgeS003G031082F00AtanP6) / (13 : Rat))) = N3.frac (-318365975694223508801370573423259974111189314642379864306494369364902048307288035156411161140747488105260092015351914533950547547061705192837597236521713665715) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-20257397137752438329909513283423380553961255767665302598059154349417395537926553089783823381120244446560324955728467804888245116706055 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (132257781910214130365547887743407675585214352128919869969147558861464366677910829821425134560812858766692422960810607900869940462647269287109375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-318365975694203141102956400447183679736476829860339741296266515704926799583223369643942762872954988634537726835101843900814582713444971222006349557051498821965 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanH0) + (((-q11EdgeS003G031082F00AtanDown) * q11EdgeS003G031082F00AtanP6) / (13 : Rat))) = N3.frac (-318365975694203141102956400447183679736476829860339741296266515704926799583223369643942762872954988634537726835101843900814582713444971222006349557051498821965) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-51086964607 : Int) * 1099511627776 - (-102173929215 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G031082F00AtanUp - q11EdgeS003G031082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-318365975694203141102956400447183679736476829860339741296266515704926799583223369643942762872954988634537726835101843900814582713444971222006349557051498821965 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-318365975691078270804090092223570700909453870388285394555458879582916783466638372533384177487214562225371171371970857142762054683926627798351381983459902355789 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanH0) + (((-q11EdgeS003G031082F00AtanDown) * q11EdgeS003G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G031082F00AtanUp - q11EdgeS003G031082F00AtanDown)) = N3.frac (-318365975691078270804090092223570700909453870388285394555458879582916783466638372533384177487214562225371171371970857142762054683926627798351381983459902355789) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G031082F00AtanSeries.lo = N3.frac (-318365975694223508801370573423259974111189314642379864306494369364902048307288035156411161140747488105260092015351914533950547547061705192837597236521713665715) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d6ed6eacb9d7961
  have hBridge53 : q11EdgeS003G031082F00AtanSeries.hi = N3.frac (-318365975691078270804090092223570700909453870388285394555458879582916783466638372533384177487214562225371171371970857142762054683926627798351381983459902355789) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b3440247c1ebd9d
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-318365975694223508801370573423259974111189314642379864306494369364902048307288035156411161140747488105260092015351914533950547547061705192837597236521713665715 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-318365975694223508801370573423259974111189314642379864306494369364902048307288035156411161140747488105260092015351914533950547547061705192837597236521713665715 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanH0) - (((-q11EdgeS003G031082F00AtanDown) * q11EdgeS003G031082F00AtanP6) / (13 : Rat))) = q11EdgeS003G031082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-318365975691078270804090092223570700909453870388285394555458879582916783466638372533384177487214562225371171371970857142762054683926627798351381983459902355789 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-318365975691078270804090092223570700909453870388285394555458879582916783466638372533384177487214562225371171371970857142762054683926627798351381983459902355789 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G031082F00AtanDown * q11EdgeS003G031082F00AtanH0) + (((-q11EdgeS003G031082F00AtanDown) * q11EdgeS003G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G031082F00AtanUp - q11EdgeS003G031082F00AtanDown)) = q11EdgeS003G031082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_80155c4ccddeab04 : q11EdgeS003G031082F00AtanShifted.lo = N3.frac (249547655816123515697669024540040885845550587901416303434912880168893542542392621850752717420220560846763441597381620014100485804502245782878021849017894241571476636506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b948625a9cb73854 : q11EdgeS003G031082F00AtanShifted.hi = N3.frac (249547655817623282049441401390874785117721764313033079119995408529941627543123861429796922313387093166816352804429641998544515837059709301679412670021582896653409945260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanShifted_exact : atanS q11EdgeS003G031082F00AtanReduced = q11EdgeS003G031082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082F00AtanReduced q11EdgeS003G031082F00AtanRatio q11EdgeS003G031082F00AtanIndex q11EdgeS003G031082F00AtanSeries q11EdgeS003G031082F00AtanShifted
    q11EdgeS003G031082F00AtanIndex_exact q11EdgeS003G031082F00AtanRatio_exact q11EdgeS003G031082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082F00AtanSeries.lo = N3.frac (-318365975694223508801370573423259974111189314642379864306494369364902048307288035156411161140747488105260092015351914533950547547061705192837597236521713665715) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d6ed6eacb9d7961
  have hBridge9 : q11EdgeS003G031082F00AtanSeries.hi = N3.frac (-318365975691078270804090092223570700909453870388285394555458879582916783466638372533384177487214562225371171371970857142762054683926627798351381983459902355789) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b3440247c1ebd9d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-318365975694223508801370573423259974111189314642379864306494369364902048307288035156411161140747488105260092015351914533950547547061705192837597236521713665715 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (249547655816123515697669024540040885845550587901416303434912880168893542542392621850752717420220560846763441597381620014100485804502245782878021849017894241571476636506614961 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G031082F00AtanSeries.lo) = N3.frac (249547655816123515697669024540040885845550587901416303434912880168893542542392621850752717420220560846763441597381620014100485804502245782878021849017894241571476636506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-318365975691078270804090092223570700909453870388285394555458879582916783466638372533384177487214562225371171371970857142762054683926627798351381983459902355789 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (249547655817623282049441401390874785117721764313033079119995408529941627543123861429796922313387093166816352804429641998544515837059709301679412670021582896653409945260299087 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G031082F00AtanSeries.hi) = N3.frac (249547655817623282049441401390874785117721764313033079119995408529941627543123861429796922313387093166816352804429641998544515837059709301679412670021582896653409945260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082F00AtanShifted.lo = N3.frac (249547655816123515697669024540040885845550587901416303434912880168893542542392621850752717420220560846763441597381620014100485804502245782878021849017894241571476636506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80155c4ccddeab04
  have hBridge21 : q11EdgeS003G031082F00AtanShifted.hi = N3.frac (249547655817623282049441401390874785117721764313033079119995408529941627543123861429796922313387093166816352804429641998544515837059709301679412670021582896653409945260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b948625a9cb73854
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (249547655816123515697669024540040885845550587901416303434912880168893542542392621850752717420220560846763441597381620014100485804502245782878021849017894241571476636506614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (249547655816123515697669024540040885845550587901416303434912880168893542542392621850752717420220560846763441597381620014100485804502245782878021849017894241571476636506614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G031082F00AtanSeries.lo) = q11EdgeS003G031082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (249547655817623282049441401390874785117721764313033079119995408529941627543123861429796922313387093166816352804429641998544515837059709301679412670021582896653409945260299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (249547655817623282049441401390874785117721764313033079119995408529941627543123861429796922313387093166816352804429641998544515837059709301679412670021582896653409945260299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G031082F00AtanSeries.hi) = q11EdgeS003G031082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_66b10d954ab2c894 : q11EdgeS003G031082F00AtanPositive.lo = N3.frac (2323938230677987487947555112816391710096659659457180982867535961100349167366287433304492627431044834776147738973109590713703174769577190187998784216491188674844914469422591153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96f7cbe3f4948a36 : q11EdgeS003G031082F00AtanPositive.hi = N3.frac (2323938230679487254307519149663485704398538843085108825431040636181620022002700609532197407149714065169796033586203187851417298729163872784500741222000955526042802418468688719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F00AtanPositive_exact : atanP q11EdgeS003G031082F00AtanMagnitude = q11EdgeS003G031082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082F00AtanMagnitude q11EdgeS003G031082F00AtanReduced q11EdgeS003G031082F00AtanShifted q11EdgeS003G031082F00AtanPositive
    q11EdgeS003G031082F00AtanReduced_exact q11EdgeS003G031082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F00AtanMagnitude = N3.frac (3649750285643602600221) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (1 : Int) * 560262680825000000000 < (3649750285643602600221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3089487604818602600220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082F00AtanShifted.lo = N3.frac (249547655816123515697669024540040885845550587901416303434912880168893542542392621850752717420220560846763441597381620014100485804502245782878021849017894241571476636506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80155c4ccddeab04
  have hBridge24 : q11EdgeS003G031082F00AtanShifted.hi = N3.frac (249547655817623282049441401390874785117721764313033079119995408529941627543123861429796922313387093166816352804429641998544515837059709301679412670021582896653409945260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b948625a9cb73854
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (249547655817623282049441401390874785117721764313033079119995408529941627543123861429796922313387093166816352804429641998544515837059709301679412670021582896653409945260299087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2323938230677987487947555112816391710096659659457180982867535961100349167366287433304492627431044834776147738973109590713703174769577190187998784216491188674844914469422591153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082F00AtanShifted.hi) = N3.frac (2323938230677987487947555112816391710096659659457180982867535961100349167366287433304492627431044834776147738973109590713703174769577190187998784216491188674844914469422591153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (249547655816123515697669024540040885845550587901416303434912880168893542542392621850752717420220560846763441597381620014100485804502245782878021849017894241571476636506614961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2323938230679487254307519149663485704398538843085108825431040636181620022002700609532197407149714065169796033586203187851417298729163872784500741222000955526042802418468688719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082F00AtanShifted.lo) = N3.frac (2323938230679487254307519149663485704398538843085108825431040636181620022002700609532197407149714065169796033586203187851417298729163872784500741222000955526042802418468688719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082F00AtanPositive.lo = N3.frac (2323938230677987487947555112816391710096659659457180982867535961100349167366287433304492627431044834776147738973109590713703174769577190187998784216491188674844914469422591153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66b10d954ab2c894
  have hBridge46 : q11EdgeS003G031082F00AtanPositive.hi = N3.frac (2323938230679487254307519149663485704398538843085108825431040636181620022002700609532197407149714065169796033586203187851417298729163872784500741222000955526042802418468688719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96f7cbe3f4948a36
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2323938230677987487947555112816391710096659659457180982867535961100349167366287433304492627431044834776147738973109590713703174769577190187998784216491188674844914469422591153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2323938230677987487947555112816391710096659659457180982867535961100349167366287433304492627431044834776147738973109590713703174769577190187998784216491188674844914469422591153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082F00AtanShifted.hi) = q11EdgeS003G031082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2323938230679487254307519149663485704398538843085108825431040636181620022002700609532197407149714065169796033586203187851417298729163872784500741222000955526042802418468688719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2323938230679487254307519149663485704398538843085108825431040636181620022002700609532197407149714065169796033586203187851417298729163872784500741222000955526042802418468688719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082F00AtanShifted.lo) = q11EdgeS003G031082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082F00AtanValue_exact : atanI q11EdgeS003G031082F00AtanArgument = q11EdgeS003G031082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082F00AtanArgument q11EdgeS003G031082F00AtanMagnitude q11EdgeS003G031082F00AtanPositive q11EdgeS003G031082F00AtanValue
    q11EdgeS003G031082F00AtanMagnitude_exact q11EdgeS003G031082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F00AtanArgument = N3.frac (3649750285643602600221) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (3649750285643602600221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3649750285643602600221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082F00AtanPositive.lo = N3.frac (2323938230677987487947555112816391710096659659457180982867535961100349167366287433304492627431044834776147738973109590713703174769577190187998784216491188674844914469422591153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66b10d954ab2c894
  have hBridge10 : q11EdgeS003G031082F00AtanPositive.hi = N3.frac (2323938230679487254307519149663485704398538843085108825431040636181620022002700609532197407149714065169796033586203187851417298729163872784500741222000955526042802418468688719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96f7cbe3f4948a36
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1559633278255 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2323938230677987487947555112816391710096659659457180982867535961100349167366287433304492627431044834776147738973109590713703174769577190187998784216491188674844914469422591153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136792800711321372536940297194114258911992886057857208117435118573439644707508239601583034837038084116140112716590157634445110546249944155986596435518852630328577462766665728 rfl
  have hInt13 : (2323938230677987487947555112816391710096659659457180982867535961100349167366287433304492627431044834776147738973109590713703174769577190187998784216491188674844914469422591153 : Int) * 1099511627776 < ((1559633278255 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1501539198540697633404661146068099116772436457986696719018952211158675320393031375117493646372076946537878672689253657905668126354965695067204331622963835369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G031082F00AtanPositive.lo) = N3.frac (1559633278255) 1099511627776 := root129_rdn_cert (1559633278255 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1559633278257 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2323938230679487254307519149663485704398538843085108825431040636181620022002700609532197407149714065169796033586203187851417298729163872784500741222000955526042802418468688719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147471353187046877163699344064750809660514852884185230975150260870652715824998201732023200273332714751074439241977216645327695496751255630406019603871918979257458715938258943 rfl
  have hInt17 : (2323938230679487254307519149663485704398538843085108825431040636181620022002700609532197407149714065169796033586203187851417298729163872784500741222000955526042802418468688719 : Int) * 1099511627776 ≤ (1559633278257 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1490860646064972128777902099197462566023914491160368696161237068861462249275541412987053480935782315902944346163866598894785541404464383592784908454610769020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G031082F00AtanPositive.hi) = N3.frac (1559633278257) 1099511627776 := root129_rup_cert (1559633278257 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082F00AtanValue.lo = N3.frac (1559633278255) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G031082F00AtanValue.hi = N3.frac (1559633278257) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1559633278255 : Int) * 1099511627776 = (1559633278255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082F00AtanPositive.lo) = q11EdgeS003G031082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1559633278257 : Int) * 1099511627776 = (1559633278257 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082F00AtanPositive.hi) = q11EdgeS003G031082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082F00 : EV := ⟨⟨((101768063915 : Rat) / 137438953472), ((814144511325 : Rat) / 1099511627776)⟩, ⟨((1149614203393 : Rat) / 1099511627776), ((574807101697 : Rat) / 549755813888)⟩, ⟨((1559633278255 : Rat) / 1099511627776), ((1559633278257 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G031082F00AtU_exact : edge q11EdgeS003G031082F00U q11EdgeS003G031082Y = q11EdgeS003G031082F00 := by
  refine q11Edge082_exact q11EdgeS003G031082F00U q11EdgeS003G031082Y q11EdgeS003G031082F00LogArgument q11EdgeS003G031082F00AtanArgument q11EdgeS003G031082F00LogValue q11EdgeS003G031082F00AtanValue q11EdgeS003G031082F00
    q11EdgeS003G031082F00LogArgument_exact q11EdgeS003G031082F00AtanArgument_exact q11EdgeS003G031082F00LogValue_exact q11EdgeS003G031082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F00U = N3.frac (3649750285643602600221) (1297885322022877645000) := rfl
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
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (3649750285643602600221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3649750285643602600221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082F00LogValue.lo = N3.frac (1149614203393) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G031082F00LogValue.hi = N3.frac (574807101697) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1149614203393 : Int) * (1099511627776 : Int) = (1149614203393 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.lo) = N3.frac (1149614203393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (574807101697 : Int) * (549755813888 : Int) = (574807101697 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.hi) = N3.frac (574807101697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082F00AtanValue.lo = N3.frac (1559633278255) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G031082F00AtanValue.hi = N3.frac (1559633278257) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1149614203393 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (50102575617 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.lo) - (1 : Rat)) = N3.frac (50102575617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3649750285643602600221 : Int) * (50102575617 : Int) * (1427040003083952140565631467520000 : Int) = (182861889669625948789870473411357 : Int) * 1297885322022877645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.lo) - (1 : Rat))) = N3.frac (182861889669625948789870473411357) (1427040003083952140565631467520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (1559633278255 : Int) * (4459500009637350439267598336 : Int) = (2730638504934467118626171875 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082F00AtanValue.lo) = N3.frac (2730638504934467118626171875) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((182861889669625948789870473411357 : Int) * 4459500009637350439267598336 + (2730638504934467118626171875 : Int) * 1427040003083952140565631467520000) * (1427040003083952140565631467520000 : Int) = (1056666211248655426750245473411357 : Int) * 1427040003083952140565631467520000 * 4459500009637350439267598336 := rfl
  have hBridge57 : ((q11EdgeS003G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F00AtanValue.lo)) = N3.frac (1056666211248655426750245473411357) (1427040003083952140565631467520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((574807101697 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (25051287809 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.hi) - (1 : Rat)) = N3.frac (25051287809) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3649750285643602600221 : Int) * (25051287809 : Int) * (713520001541976070282815733760000 : Int) = (91430944836637849537757038005789 : Int) * 1297885322022877645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.hi) - (1 : Rat))) = N3.frac (91430944836637849537757038005789) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (1559633278257 : Int) * (4459500009637350439267598336 : Int) = (2730638504937968760381328125 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082F00AtanValue.hi) = N3.frac (2730638504937968760381328125) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((91430944836637849537757038005789 : Int) * 4459500009637350439267598336 + (2730638504937968760381328125 : Int) * 713520001541976070282815733760000) * (713520001541976070282815733760000 : Int) = (528333105626712851198769538005789 : Int) * 713520001541976070282815733760000 * 4459500009637350439267598336 := rfl
  have hBridge77 : ((q11EdgeS003G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F00AtanValue.hi)) = N3.frac (528333105626712851198769538005789) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1427040003083952140565631467520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (814144511320 : Int) * 1427040003083952140565631467520000 ≤ (1056666211248655426750245473411357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1032301342424354766812010388652032 rfl
  have hInt80 : (1056666211248655426750245473411357 : Int) * 1099511627776 < ((814144511320 : Int)+1) * 1427040003083952140565631467520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394738660659597373753621078867967 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F00AtanValue.lo))) = N3.frac (814144511320) 1099511627776 := root129_rdn_cert (814144511320 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (713520001541976070282815733760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((814144511325 : Int)-1) * 713520001541976070282815733760000 < (528333105626712851198769538005789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284557435992273624254871202955263 rfl
  have hInt84 : (528333105626712851198769538005789 : Int) * 1099511627776 ≤ (814144511325 : Int) * 713520001541976070282815733760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428962565549702446027944530804736 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F00AtanValue.hi))) = N3.frac (814144511325) 1099511627776 := root129_rup_cert (814144511325 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082F00.g.lo = N3.frac (101768063915) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (814144511320 : Int) * 137438953472 = (101768063915 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F00AtanValue.lo))) = q11EdgeS003G031082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082F00.g.hi = N3.frac (814144511325) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (814144511325 : Int) * 1099511627776 = (814144511325 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F00AtanValue.hi))) = q11EdgeS003G031082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082F00.l.lo = N3.frac (1149614203393) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1149614203393 : Int) * 1099511627776 = (1149614203393 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.lo) = q11EdgeS003G031082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082F00.l.hi = N3.frac (574807101697) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (574807101697 : Int) * 549755813888 = (574807101697 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F00LogValue.hi) = q11EdgeS003G031082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082F00.a.lo = N3.frac (1559633278255) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1559633278255 : Int) * 1099511627776 = (1559633278255 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G031082F00AtanValue.lo = q11EdgeS003G031082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082F00.a.hi = N3.frac (1559633278257) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1559633278257 : Int) * 1099511627776 = (1559633278257 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G031082F00AtanValue.hi = q11EdgeS003G031082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082F00_exact : edge (q11EdgeS003G031082X + frequencyEdge 0) q11EdgeS003G031082Y = q11EdgeS003G031082F00 := by
  rw [q11EdgeS003G031082F00U_exact]
  exact q11EdgeS003G031082F00AtU_exact

end Li2Lean.P0.Q11Data
end
