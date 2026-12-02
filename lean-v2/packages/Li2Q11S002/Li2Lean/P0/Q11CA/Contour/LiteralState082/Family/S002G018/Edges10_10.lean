/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G018.Coordinates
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
def q11EdgeS002G018082F01U : Rat := ((305791680194017443821 : Rat) / 78572607196634645000)
def q11EdgeS002G018082F01LogArgument : Rat := ((93691934246182720059902749566834891080041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082F01AtanArgument : Rat := ((305791680194017443821 : Rat) / 13541882081250000000)
theorem q11EdgeS002G018082F01U_exact : q11EdgeS002G018082X + frequencyEdge 1 = q11EdgeS002G018082F01U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 2 + (3 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (305791680194017443821 : Int) * 78572607196634645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G018082X + frequencyEdge 1) = N3.frac (305791680194017443821) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082F01U = N3.frac (305791680194017443821) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305791680194017443821 : Int) * 78572607196634645000 = (305791680194017443821 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X + frequencyEdge 1) = q11EdgeS002G018082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082F01LogArgument_exact : q11EdgeS002G018082F01U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082F01LogArgument := by
  have hBridge1 : q11EdgeS002G018082F01U = N3.frac (305791680194017443821) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305791680194017443821 : Int) * (305791680194017443821 : Int) * (6173654601676642407004213614276025000000 : Int) = (93508551675880240228301187066834891080041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082F01U * q11EdgeS002G018082F01U) = N3.frac (93508551675880240228301187066834891080041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01U ^ 2) = (q11EdgeS002G018082F01U * q11EdgeS002G018082F01U) := pow_two q11EdgeS002G018082F01U
  have hBridge8 : (q11EdgeS002G018082F01U ^ 2) = N3.frac (93508551675880240228301187066834891080041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt10 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2708376416250000 : Int) * (2708376416250000 : Int) * (246946184067065696280168544571041 : Int) = (7335302812099193264062500000000 : Int) * 15714521439326929 * 15714521439326929 := rfl
  have hBridge14 : (q11EdgeS002G018082Y * q11EdgeS002G018082Y) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G018082Y ^ 2) = (q11EdgeS002G018082Y * q11EdgeS002G018082Y) := pow_two q11EdgeS002G018082Y
  have hBridge16 : (q11EdgeS002G018082Y ^ 2) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := hBridge15.trans hBridge14
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((93508551675880240228301187066834891080041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (93691934246182720059902749566834891080041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082F01U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (93691934246182720059902749566834891080041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082F01LogArgument = N3.frac (93691934246182720059902749566834891080041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93691934246182720059902749566834891080041 : Int) * 6173654601676642407004213614276025000000 = (93691934246182720059902749566834891080041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082F01U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082F01AtanArgument_exact : q11EdgeS002G018082F01U / q11EdgeS002G018082Y = q11EdgeS002G018082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G018082F01U = N3.frac (305791680194017443821) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305791680194017443821 : Int) * 15714521439326929 * (13541882081250000000 : Int) = (305791680194017443821 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082F01U / q11EdgeS002G018082Y) = N3.frac (305791680194017443821) (13541882081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082F01AtanArgument = N3.frac (305791680194017443821) (13541882081250000000) := rfl
  have hInt10 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305791680194017443821 : Int) * 13541882081250000000 = (305791680194017443821 : Int) * 13541882081250000000 := rfl
  have hBridge13 : (q11EdgeS002G018082F01U / q11EdgeS002G018082Y) = q11EdgeS002G018082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082F01LogK : Int := 4
def q11EdgeS002G018082F01LogDown : Rat := ((260723230857 : Rat) / 274877906944)
def q11EdgeS002G018082F01LogUp : Rat := ((1042892923429 : Rat) / 1099511627776)
def q11EdgeS002G018082F01LogY : Rat := ((-14154676087 : Rat) / 535601137801)
theorem q11EdgeS002G018082F01LogK_exact : logRed q11EdgeS002G018082F01LogArgument = q11EdgeS002G018082F01LogK := by
  have hBridge1 : q11EdgeS002G018082F01LogArgument = N3.frac (93691934246182720059902749566834891080041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2962007583892648849163209355070772417561 : Int) * 93691934246182720059902749566834891080041 + (-44951691938093959764404455919172242043357 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082F01LogArgument.num = (93691934246182720059902749566834891080041 : Int) ∧ q11EdgeS002G018082F01LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (2962007583892648849163209355070772417561) (-44951691938093959764404455919172242043357) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93691934246182720059902749566834891080041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93691934246182720059902749566834891080041 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93691934246182720059902749566834891080041 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6173654601676642407004213614276025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6173654601676642407004213614276025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6173654601676642407004213614276025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98778473626826278512067417828416400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93691934246182720059902749566834891080041 : Int) * 1 * (98778473626826278512067417828416400000000 : Int) = (93691934246182720059902749566834891080041 : Int) * 6173654601676642407004213614276025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082F01LogArgument / pow2z (4 : Int)) = N3.frac (93691934246182720059902749566834891080041) (98778473626826278512067417828416400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98778473626826278512067417828416400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98778473626826278512067417828416399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93691934246182720059902749566834891080041 : Int) * 3 ≤ (4 : Int) * 98778473626826278512067417828416400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114038091768756953868561422613160926759877 rfl
  have hBridge42 : (q11EdgeS002G018082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98778473626826278512067417828416400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98778473626826278512067417828416399999999 rfl
  have hInt45 : (2 : Int) * 98778473626826278512067417828416400000000 ≤ (93691934246182720059902749566834891080041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83518855484895603155573413043671873240123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G018082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G018082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93691934246182720059902749566834891080041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G018082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G018082F01LogDown_exact : rdn (q11EdgeS002G018082F01LogArgument / pow2z q11EdgeS002G018082F01LogK) = q11EdgeS002G018082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G018082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F01LogArgument = N3.frac (93691934246182720059902749566834891080041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98778473626826278512067417828416400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93691934246182720059902749566834891080041 : Int) * 1 * (98778473626826278512067417828416400000000 : Int) = (93691934246182720059902749566834891080041 : Int) * 6173654601676642407004213614276025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F01LogArgument / pow2z q11EdgeS002G018082F01LogK) = N3.frac (93691934246182720059902749566834891080041) (98778473626826278512067417828416400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98778473626826278512067417828416400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1042892923428 : Int) * 98778473626826278512067417828416400000000 ≤ (93691934246182720059902749566834891080041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65866524443273049184363307948123414818816 rfl
  have hInt18 : (93691934246182720059902749566834891080041 : Int) * 1099511627776 < ((1042892923428 : Int)+1) * 98778473626826278512067417828416400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32911949183553229327704109880292985181183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082F01LogArgument / pow2z q11EdgeS002G018082F01LogK)) = N3.frac (1042892923428) 1099511627776 := root129_rdn_cert (1042892923428 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082F01LogDown = N3.frac (260723230857) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042892923428 : Int) * 274877906944 = (260723230857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082F01LogArgument / pow2z q11EdgeS002G018082F01LogK)) = q11EdgeS002G018082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082F01LogUp_exact : rup (q11EdgeS002G018082F01LogArgument / pow2z q11EdgeS002G018082F01LogK) = q11EdgeS002G018082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G018082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F01LogArgument = N3.frac (93691934246182720059902749566834891080041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98778473626826278512067417828416400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93691934246182720059902749566834891080041 : Int) * 1 * (98778473626826278512067417828416400000000 : Int) = (93691934246182720059902749566834891080041 : Int) * 6173654601676642407004213614276025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F01LogArgument / pow2z q11EdgeS002G018082F01LogK) = N3.frac (93691934246182720059902749566834891080041) (98778473626826278512067417828416400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98778473626826278512067417828416400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1042892923429 : Int)-1) * 98778473626826278512067417828416400000000 < (93691934246182720059902749566834891080041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866524443273049184363307948123414818815 rfl
  have hInt18 : (93691934246182720059902749566834891080041 : Int) * 1099511627776 ≤ (1042892923429 : Int) * 98778473626826278512067417828416400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32911949183553229327704109880292985181184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082F01LogArgument / pow2z q11EdgeS002G018082F01LogK)) = N3.frac (1042892923429) 1099511627776 := root129_rup_cert (1042892923429 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082F01LogUp = N3.frac (1042892923429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042892923429 : Int) * 1099511627776 = (1042892923429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082F01LogArgument / pow2z q11EdgeS002G018082F01LogK)) = q11EdgeS002G018082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082F01LogY_exact : logCoordinate q11EdgeS002G018082F01LogDown = q11EdgeS002G018082F01LogY := by
  have hBridge1 : q11EdgeS002G018082F01LogDown = N3.frac (260723230857) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((260723230857 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-14154676087 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082F01LogDown - (1 : Rat)) = N3.frac (-14154676087) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((260723230857 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (535601137801 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082F01LogDown + (1 : Rat)) = N3.frac (535601137801) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14154676087 : Int) * 274877906944 * (535601137801 : Int) = (-14154676087 : Int) * 274877906944 * (535601137801 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082F01LogDown - (1 : Rat)) / (q11EdgeS002G018082F01LogDown + (1 : Rat))) = N3.frac (-14154676087) (535601137801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082F01LogDown = ((q11EdgeS002G018082F01LogDown - (1 : Rat)) / (q11EdgeS002G018082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082F01LogDown = N3.frac (-14154676087) (535601137801) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt23 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14154676087 : Int) * 535601137801 = (-14154676087 : Int) * 535601137801 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082F01LogDown = q11EdgeS002G018082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082F01LogH0 : Rat := ((6733165439554966802807450120406557068063016463101590264622606612648156207638985461025466463488087240678918504558294500908 : Rat) / 6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465)
def q11EdgeS002G018082F01LogH1 : Rat := ((7825209192380737522325570029895981664150131751980465068397375374988656227701367935349124613117347 : Rat) / 23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465)
def q11EdgeS002G018082F01LogH2 : Rat := ((16368123797701330665258564920508159286380026698416237682697111335018377568 : Rat) / 81799789209967091413980899294155218163793309037719451477183105296213865465)
def q11EdgeS002G018082F01LogH3 : Rat := ((8151492712966626601977387522271163467341888453455 : Rat) / 57029451986850516433720601131544430961492894702293)
def q11EdgeS002G018082F01LogH4 : Rat := ((3157357560647134708955732 : Rat) / 28399989302558853320444499)
def q11EdgeS002G018082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082F01LogP1 : Rat := ((200354855127889631569 : Rat) / 286868578813725791115601)
def q11EdgeS002G018082F01LogP2 : Rat := ((40142067973317642194376592852854561401761 : Rat) / 82293581510606805820664648097466711344145591201)
def q11EdgeS002G018082F01LogP3 : Rat := ((8042658213327954354321551859274303129327510387267302477793009 : Rat) / 23607442773439276021350908887202083164153913142198975895290939479426801)
def q11EdgeS002G018082F01LogP4 : Rat := ((1611385621174453957844617033882515958941377154070853296342994860814123725253901121 : Rat) / 6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401)
def q11EdgeS002G018082F01LogP5 : Rat := ((322848932685572165835719480097563501802022128823953927418667942194913728728883915896595650344646088849 : Rat) / 1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001)
def q11EdgeS002G018082F01LogP6 : Rat := ((64684351136411602931654236266314254546550006747356687289128262891014332197043777234171591211017867181603248069595449274081 : Rat) / 557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601)
theorem q11EdgeS002G018082F01LogH6_exact : hsum (q11EdgeS002G018082F01LogY ^ 2) 6 0 = q11EdgeS002G018082F01LogH6 := by
  have hBridge1 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt2 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge6 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge8 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082F01LogH5_exact : hsum (q11EdgeS002G018082F01LogY ^ 2) 5 1 = q11EdgeS002G018082F01LogH5 := by
  have hBridge1 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt2 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge6 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge8 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200354855127889631569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 286868578813725791115601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH6)) = q11EdgeS002G018082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 5 0 q11EdgeS002G018082F01LogH6 q11EdgeS002G018082F01LogH5 q11EdgeS002G018082F01LogH6_exact hBridge32
theorem q11EdgeS002G018082F01LogH4_exact : hsum (q11EdgeS002G018082F01LogY ^ 2) 4 2 = q11EdgeS002G018082F01LogH4 := by
  have hBridge1 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt2 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge6 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge8 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F01LogH4 = N3.frac (3157357560647134708955732) (28399989302558853320444499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3155554366950983702271611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200354855127889631569 : Int) * (1 : Int) * (3155554366950983702271611 : Int) = (200354855127889631569 : Int) * 286868578813725791115601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH5) = N3.frac (200354855127889631569) (3155554366950983702271611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3155554366950983702271611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28399989302558853320444499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3155554366950983702271611 + (200354855127889631569 : Int) * 9) * (28399989302558853320444499 : Int) = (3157357560647134708955732 : Int) * 9 * 3155554366950983702271611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH5)) = N3.frac (3157357560647134708955732) (28399989302558853320444499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28399989302558853320444499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28399989302558853320444499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3157357560647134708955732 : Int) * 28399989302558853320444499 = (3157357560647134708955732 : Int) * 28399989302558853320444499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH5)) = q11EdgeS002G018082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 4 1 q11EdgeS002G018082F01LogH5 q11EdgeS002G018082F01LogH4 q11EdgeS002G018082F01LogH5_exact hBridge32
theorem q11EdgeS002G018082F01LogH3_exact : hsum (q11EdgeS002G018082F01LogY ^ 2) 3 3 = q11EdgeS002G018082F01LogH3 := by
  have hBridge1 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt2 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge6 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge8 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F01LogH3 = N3.frac (8151492712966626601977387522271163467341888453455) (57029451986850516433720601131544430961492894702293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F01LogH4 = N3.frac (3157357560647134708955732) (28399989302558853320444499) := rfl
  have hInt19 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28399989302558853320444499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8147064569550073776245800161649204423070413528899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200354855127889631569 : Int) * (3157357560647134708955732 : Int) * (8147064569550073776245800161649204423070413528899 : Int) = (632591916650403675941051517422720610210703508 : Int) * 286868578813725791115601 * 28399989302558853320444499 := rfl
  have hBridge23 : ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH4) = N3.frac (632591916650403675941051517422720610210703508) (8147064569550073776245800161649204423070413528899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8147064569550073776245800161649204423070413528899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57029451986850516433720601131544430961492894702293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8147064569550073776245800161649204423070413528899 + (632591916650403675941051517422720610210703508 : Int) * 7) * (57029451986850516433720601131544430961492894702293 : Int) = (8151492712966626601977387522271163467341888453455 : Int) * 7 * 8147064569550073776245800161649204423070413528899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH4)) = N3.frac (8151492712966626601977387522271163467341888453455) (57029451986850516433720601131544430961492894702293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57029451986850516433720601131544430961492894702293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57029451986850516433720601131544430961492894702293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8151492712966626601977387522271163467341888453455 : Int) * 57029451986850516433720601131544430961492894702293 = (8151492712966626601977387522271163467341888453455 : Int) * 57029451986850516433720601131544430961492894702293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH4)) = q11EdgeS002G018082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 3 2 q11EdgeS002G018082F01LogH4 q11EdgeS002G018082F01LogH3 q11EdgeS002G018082F01LogH4_exact hBridge32
theorem q11EdgeS002G018082F01LogH2_exact : hsum (q11EdgeS002G018082F01LogY ^ 2) 2 4 = q11EdgeS002G018082F01LogH2 := by
  have hBridge1 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt2 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge6 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge8 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F01LogH2 = N3.frac (16368123797701330665258564920508159286380026698416237682697111335018377568) (81799789209967091413980899294155218163793309037719451477183105296213865465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F01LogH3 = N3.frac (8151492712966626601977387522271163467341888453455) (57029451986850516433720601131544430961492894702293) := rfl
  have hInt19 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57029451986850516433720601131544430961492894702293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16359957841993418282796179858831043632758661807543890295436621059242773093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200354855127889631569 : Int) * (8151492712966626601977387522271163467341888453455 : Int) * (16359957841993418282796179858831043632758661807543890295436621059242773093 : Int) = (1633191141582476492477012335423130724272978174469477452098055155120895 : Int) * 286868578813725791115601 * 57029451986850516433720601131544430961492894702293 := rfl
  have hBridge23 : ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH3) = N3.frac (1633191141582476492477012335423130724272978174469477452098055155120895) (16359957841993418282796179858831043632758661807543890295436621059242773093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16359957841993418282796179858831043632758661807543890295436621059242773093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81799789209967091413980899294155218163793309037719451477183105296213865465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16359957841993418282796179858831043632758661807543890295436621059242773093 + (1633191141582476492477012335423130724272978174469477452098055155120895 : Int) * 5) * (81799789209967091413980899294155218163793309037719451477183105296213865465 : Int) = (16368123797701330665258564920508159286380026698416237682697111335018377568 : Int) * 5 * 16359957841993418282796179858831043632758661807543890295436621059242773093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH3)) = N3.frac (16368123797701330665258564920508159286380026698416237682697111335018377568) (81799789209967091413980899294155218163793309037719451477183105296213865465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81799789209967091413980899294155218163793309037719451477183105296213865465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81799789209967091413980899294155218163793309037719451477183105296213865465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16368123797701330665258564920508159286380026698416237682697111335018377568 : Int) * 81799789209967091413980899294155218163793309037719451477183105296213865465 = (16368123797701330665258564920508159286380026698416237682697111335018377568 : Int) * 81799789209967091413980899294155218163793309037719451477183105296213865465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH3)) = q11EdgeS002G018082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 2 3 q11EdgeS002G018082F01LogH3 q11EdgeS002G018082F01LogH2 q11EdgeS002G018082F01LogH3_exact hBridge32
theorem q11EdgeS002G018082F01LogH1_exact : hsum (q11EdgeS002G018082F01LogY ^ 2) 1 5 = q11EdgeS002G018082F01LogH1 := by
  have hBridge1 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt2 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge6 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge8 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F01LogH1 = N3.frac (7825209192380737522325570029895981664150131751980465068397375374988656227701367935349124613117347) (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F01LogH2 = N3.frac (16368123797701330665258564920508159286380026698416237682697111335018377568) (81799789209967091413980899294155218163793309037719451477183105296213865465) := rfl
  have hInt19 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81799789209967091413980899294155218163793309037719451477183105296213865465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200354855127889631569 : Int) * (16368123797701330665258564920508159286380026698416237682697111335018377568 : Int) * (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 : Int) = (3279433072203812760708737580037458315945029987450821604743151863493731354827966675015654244192 : Int) * 286868578813725791115601 * 81799789209967091413980899294155218163793309037719451477183105296213865465 := rfl
  have hBridge23 : ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH2) = N3.frac (3279433072203812760708737580037458315945029987450821604743151863493731354827966675015654244192) (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 + (3279433072203812760708737580037458315945029987450821604743151863493731354827966675015654244192 : Int) * 3) * (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 : Int) = (7825209192380737522325570029895981664150131751980465068397375374988656227701367935349124613117347 : Int) * 3 * 23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH2)) = N3.frac (7825209192380737522325570029895981664150131751980465068397375374988656227701367935349124613117347) (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7825209192380737522325570029895981664150131751980465068397375374988656227701367935349124613117347 : Int) * 23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 = (7825209192380737522325570029895981664150131751980465068397375374988656227701367935349124613117347 : Int) * 23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH2)) = q11EdgeS002G018082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 1 4 q11EdgeS002G018082F01LogH2 q11EdgeS002G018082F01LogH1 q11EdgeS002G018082F01LogH2_exact hBridge32
theorem q11EdgeS002G018082F01LogH0_exact : hsum (q11EdgeS002G018082F01LogY ^ 2) 0 6 = q11EdgeS002G018082F01LogH0 := by
  have hBridge1 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt2 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge6 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge8 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F01LogH0 = N3.frac (6733165439554966802807450120406557068063016463101590264622606612648156207638985461025466463488087240678918504558294500908) (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F01LogH1 = N3.frac (7825209192380737522325570029895981664150131751980465068397375374988656227701367935349124613117347) (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465) := rfl
  have hInt19 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200354855127889631569 : Int) * (7825209192380737522325570029895981664150131751980465068397375374988656227701367935349124613117347 : Int) * (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 : Int) = (1567818654084872891642523409834866134594763755820681886874911389319037567139847018503648553247166914327932172392727443 : Int) * 286868578813725791115601 * 23465789277925601128694583876947832617502560165979042740377896669375487489039619906022326876619465 := rfl
  have hBridge23 : ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH1) = N3.frac (1567818654084872891642523409834866134594763755820681886874911389319037567139847018503648553247166914327932172392727443) (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 + (1567818654084872891642523409834866134594763755820681886874911389319037567139847018503648553247166914327932172392727443 : Int) * 1) * (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 : Int) = (6733165439554966802807450120406557068063016463101590264622606612648156207638985461025466463488087240678918504558294500908 : Int) * 1 * 6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH1)) = N3.frac (6733165439554966802807450120406557068063016463101590264622606612648156207638985461025466463488087240678918504558294500908) (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6733165439554966802807450120406557068063016463101590264622606612648156207638985461025466463488087240678918504558294500908 : Int) * 6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 = (6733165439554966802807450120406557068063016463101590264622606612648156207638985461025466463488087240678918504558294500908 : Int) * 6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082F01LogY ^ 2) * q11EdgeS002G018082F01LogH1)) = q11EdgeS002G018082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 0 5 q11EdgeS002G018082F01LogH1 q11EdgeS002G018082F01LogH0 q11EdgeS002G018082F01LogH1_exact hBridge32
theorem q11EdgeS002G018082F01LogP0_exact : (q11EdgeS002G018082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082F01LogP0 := by
  have hBridge1 : q11EdgeS002G018082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082F01LogP1_exact : (q11EdgeS002G018082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082F01LogP1 := by
  have hBridge1 : q11EdgeS002G018082F01LogP1 = N3.frac (200354855127889631569) (286868578813725791115601) := rfl
  have hBridge2 : q11EdgeS002G018082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt4 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge8 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge10 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (200354855127889631569 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 1 * 286868578813725791115601 := rfl
  have hBridge15 : (q11EdgeS002G018082F01LogP0 * (q11EdgeS002G018082F01LogY ^ 2)) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200354855127889631569 : Int) * 286868578813725791115601 = (200354855127889631569 : Int) * 286868578813725791115601 := rfl
  have hBridge19 : (q11EdgeS002G018082F01LogP0 * (q11EdgeS002G018082F01LogY ^ 2)) = q11EdgeS002G018082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 0 q11EdgeS002G018082F01LogP0 q11EdgeS002G018082F01LogP1 q11EdgeS002G018082F01LogP0_exact hBridge19
theorem q11EdgeS002G018082F01LogP2_exact : (q11EdgeS002G018082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082F01LogP2 := by
  have hBridge1 : q11EdgeS002G018082F01LogP2 = N3.frac (40142067973317642194376592852854561401761) (82293581510606805820664648097466711344145591201) := rfl
  have hBridge2 : q11EdgeS002G018082F01LogP1 = N3.frac (200354855127889631569) (286868578813725791115601) := rfl
  have hBridge3 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt4 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge8 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge10 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge9.trans hBridge8
  have hInt11 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82293581510606805820664648097466711344145591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200354855127889631569 : Int) * (200354855127889631569 : Int) * (82293581510606805820664648097466711344145591201 : Int) = (40142067973317642194376592852854561401761 : Int) * 286868578813725791115601 * 286868578813725791115601 := rfl
  have hBridge15 : (q11EdgeS002G018082F01LogP1 * (q11EdgeS002G018082F01LogY ^ 2)) = N3.frac (40142067973317642194376592852854561401761) (82293581510606805820664648097466711344145591201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82293581510606805820664648097466711344145591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82293581510606805820664648097466711344145591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40142067973317642194376592852854561401761 : Int) * 82293581510606805820664648097466711344145591201 = (40142067973317642194376592852854561401761 : Int) * 82293581510606805820664648097466711344145591201 := rfl
  have hBridge19 : (q11EdgeS002G018082F01LogP1 * (q11EdgeS002G018082F01LogY ^ 2)) = q11EdgeS002G018082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 1 q11EdgeS002G018082F01LogP1 q11EdgeS002G018082F01LogP2 q11EdgeS002G018082F01LogP1_exact hBridge19
theorem q11EdgeS002G018082F01LogP3_exact : (q11EdgeS002G018082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082F01LogP3 := by
  have hBridge1 : q11EdgeS002G018082F01LogP3 = N3.frac (8042658213327954354321551859274303129327510387267302477793009) (23607442773439276021350908887202083164153913142198975895290939479426801) := rfl
  have hBridge2 : q11EdgeS002G018082F01LogP2 = N3.frac (40142067973317642194376592852854561401761) (82293581510606805820664648097466711344145591201) := rfl
  have hBridge3 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt4 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge8 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge10 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge9.trans hBridge8
  have hInt11 : (82293581510606805820664648097466711344145591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23607442773439276021350908887202083164153913142198975895290939479426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40142067973317642194376592852854561401761 : Int) * (200354855127889631569 : Int) * (23607442773439276021350908887202083164153913142198975895290939479426801 : Int) = (8042658213327954354321551859274303129327510387267302477793009 : Int) * 82293581510606805820664648097466711344145591201 * 286868578813725791115601 := rfl
  have hBridge15 : (q11EdgeS002G018082F01LogP2 * (q11EdgeS002G018082F01LogY ^ 2)) = N3.frac (8042658213327954354321551859274303129327510387267302477793009) (23607442773439276021350908887202083164153913142198975895290939479426801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23607442773439276021350908887202083164153913142198975895290939479426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23607442773439276021350908887202083164153913142198975895290939479426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8042658213327954354321551859274303129327510387267302477793009 : Int) * 23607442773439276021350908887202083164153913142198975895290939479426801 = (8042658213327954354321551859274303129327510387267302477793009 : Int) * 23607442773439276021350908887202083164153913142198975895290939479426801 := rfl
  have hBridge19 : (q11EdgeS002G018082F01LogP2 * (q11EdgeS002G018082F01LogY ^ 2)) = q11EdgeS002G018082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 2 q11EdgeS002G018082F01LogP2 q11EdgeS002G018082F01LogP3 q11EdgeS002G018082F01LogP2_exact hBridge19
theorem q11EdgeS002G018082F01LogP4_exact : (q11EdgeS002G018082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082F01LogP4 := by
  have hBridge1 : q11EdgeS002G018082F01LogP4 = N3.frac (1611385621174453957844617033882515958941377154070853296342994860814123725253901121) (6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401) := rfl
  have hBridge2 : q11EdgeS002G018082F01LogP3 = N3.frac (8042658213327954354321551859274303129327510387267302477793009) (23607442773439276021350908887202083164153913142198975895290939479426801) := rfl
  have hBridge3 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt4 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge8 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge10 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge9.trans hBridge8
  have hInt11 : (23607442773439276021350908887202083164153913142198975895290939479426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8042658213327954354321551859274303129327510387267302477793009 : Int) * (200354855127889631569 : Int) * (6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401 : Int) = (1611385621174453957844617033882515958941377154070853296342994860814123725253901121 : Int) * 23607442773439276021350908887202083164153913142198975895290939479426801 * 286868578813725791115601 := rfl
  have hBridge15 : (q11EdgeS002G018082F01LogP3 * (q11EdgeS002G018082F01LogY ^ 2)) = N3.frac (1611385621174453957844617033882515958941377154070853296342994860814123725253901121) (6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1611385621174453957844617033882515958941377154070853296342994860814123725253901121 : Int) * 6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401 = (1611385621174453957844617033882515958941377154070853296342994860814123725253901121 : Int) * 6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401 := rfl
  have hBridge19 : (q11EdgeS002G018082F01LogP3 * (q11EdgeS002G018082F01LogY ^ 2)) = q11EdgeS002G018082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 3 q11EdgeS002G018082F01LogP3 q11EdgeS002G018082F01LogP4 q11EdgeS002G018082F01LogP3_exact hBridge19
theorem q11EdgeS002G018082F01LogP5_exact : (q11EdgeS002G018082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082F01LogP5 := by
  have hBridge1 : q11EdgeS002G018082F01LogP5 = N3.frac (322848932685572165835719480097563501802022128823953927418667942194913728728883915896595650344646088849) (1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001) := rfl
  have hBridge2 : q11EdgeS002G018082F01LogP4 = N3.frac (1611385621174453957844617033882515958941377154070853296342994860814123725253901121) (6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401) := rfl
  have hBridge3 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt4 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge8 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge10 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge9.trans hBridge8
  have hInt11 : (6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1611385621174453957844617033882515958941377154070853296342994860814123725253901121 : Int) * (200354855127889631569 : Int) * (1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001 : Int) = (322848932685572165835719480097563501802022128823953927418667942194913728728883915896595650344646088849 : Int) * 6772233557842886328627585534472678966090204954106505841378902357684123373460207765085808622401 * 286868578813725791115601 := rfl
  have hBridge15 : (q11EdgeS002G018082F01LogP4 * (q11EdgeS002G018082F01LogY ^ 2)) = N3.frac (322848932685572165835719480097563501802022128823953927418667942194913728728883915896595650344646088849) (1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (322848932685572165835719480097563501802022128823953927418667942194913728728883915896595650344646088849 : Int) * 1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001 = (322848932685572165835719480097563501802022128823953927418667942194913728728883915896595650344646088849 : Int) * 1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001 := rfl
  have hBridge19 : (q11EdgeS002G018082F01LogP4 * (q11EdgeS002G018082F01LogY ^ 2)) = q11EdgeS002G018082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 4 q11EdgeS002G018082F01LogP4 q11EdgeS002G018082F01LogP5 q11EdgeS002G018082F01LogP4_exact hBridge19
theorem q11EdgeS002G018082F01LogP6_exact : (q11EdgeS002G018082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082F01LogP6 := by
  have hBridge1 : q11EdgeS002G018082F01LogP6 = N3.frac (64684351136411602931654236266314254546550006747356687289128262891014332197043777234171591211017867181603248069595449274081) (557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601) := rfl
  have hBridge2 : q11EdgeS002G018082F01LogP5 = N3.frac (322848932685572165835719480097563501802022128823953927418667942194913728728883915896595650344646088849) (1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001) := rfl
  have hBridge3 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hInt4 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge8 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge10 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge9.trans hBridge8
  have hInt11 : (1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (322848932685572165835719480097563501802022128823953927418667942194913728728883915896595650344646088849 : Int) * (200354855127889631569 : Int) * (557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601 : Int) = (64684351136411602931654236266314254546550006747356687289128262891014332197043777234171591211017867181603248069595449274081 : Int) * 1942741016133010657984360056853310880787423289854478956056488225471525878808613452815862284252479097767558606749178001 * 286868578813725791115601 := rfl
  have hBridge15 : (q11EdgeS002G018082F01LogP5 * (q11EdgeS002G018082F01LogY ^ 2)) = N3.frac (64684351136411602931654236266314254546550006747356687289128262891014332197043777234171591211017867181603248069595449274081) (557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64684351136411602931654236266314254546550006747356687289128262891014332197043777234171591211017867181603248069595449274081 : Int) * 557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601 = (64684351136411602931654236266314254546550006747356687289128262891014332197043777234171591211017867181603248069595449274081 : Int) * 557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601 := rfl
  have hBridge19 : (q11EdgeS002G018082F01LogP5 * (q11EdgeS002G018082F01LogY ^ 2)) = q11EdgeS002G018082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01LogY ^ 2) 5 q11EdgeS002G018082F01LogP5 q11EdgeS002G018082F01LogP6 q11EdgeS002G018082F01LogP5_exact hBridge19
def q11EdgeS002G018082F01LogPositive : QI := ⟨((747591250151 : Rat) / 274877906944), ((2990365000607 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G018082F01LogPositive_exact : logPos q11EdgeS002G018082F01LogArgument q11EdgeS002G018082F01LogK = q11EdgeS002G018082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082F01LogArgument q11EdgeS002G018082F01LogK q11EdgeS002G018082F01LogDown q11EdgeS002G018082F01LogUp q11EdgeS002G018082F01LogY q11EdgeS002G018082F01LogH0 q11EdgeS002G018082F01LogP6 q11EdgeS002G018082F01LogPositive
    q11EdgeS002G018082F01LogDown_exact q11EdgeS002G018082F01LogUp_exact q11EdgeS002G018082F01LogY_exact q11EdgeS002G018082F01LogH0_exact q11EdgeS002G018082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F01LogDown = N3.frac (260723230857) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G018082F01LogUp = N3.frac (1042892923429) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082F01LogY = N3.frac (-14154676087) (535601137801) := rfl
  have hBridge7 : q11EdgeS002G018082F01LogH0 = N3.frac (6733165439554966802807450120406557068063016463101590264622606612648156207638985461025466463488087240678918504558294500908) (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465) := rfl
  have hBridge8 : q11EdgeS002G018082F01LogP6 = N3.frac (64684351136411602931654236266314254546550006747356687289128262891014332197043777234171591211017867181603248069595449274081) (557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (260723230857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260723230856 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (535601137801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535601137800 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14154676087 : Int) * 1 < (0 : Int) * 535601137801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14154676086 rfl
  have hBridge16 : q11EdgeS002G018082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082F01LogY) = N3.frac (14154676087) (535601137801) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14154676087) (535601137801))
  have hInt18 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14154676087 : Int) * (6733165439554966802807450120406557068063016463101590264622606612648156207638985461025466463488087240678918504558294500908 : Int) * (3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465 : Int) = (-95305775837083532525777458684763964049312410539351397570325611899658928416908154234117840648755287075007701401493091669506067386996 : Int) * 535601137801 * 6731597620900881929915807596996722201928421699345769582735731701258837170071845614006962814934840073764590572385901773465 := rfl
  have hBridge22 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0) = N3.frac (-95305775837083532525777458684763964049312410539351397570325611899658928416908154234117840648755287075007701401493091669506067386996) (3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-95305775837083532525777458684763964049312410539351397570325611899658928416908154234117840648755287075007701401493091669506067386996 : Int) * (3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465 : Int) = (-190611551674167065051554917369527928098624821078702795140651223799317856833816308468235681297510574150015402802986183339012134773992 : Int) * 1 * 3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0)) = N3.frac (-190611551674167065051554917369527928098624821078702795140651223799317856833816308468235681297510574150015402802986183339012134773992) (3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (298496595473144470130539341911282108547247341487949958193748332764755767518383410337551156856663918567749255239880208705047790781028951428646380216311401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14154676087 : Int) * (64684351136411602931654236266314254546550006747356687289128262891014332197043777234171591211017867181603248069595449274081 : Int) * (298496595473144470130539341911282108547247341487949958193748332764755767518383410337551156856663918567749255239880208705047790781028951428646380216311401 : Int) = (915586038233676591006025313431046542457282408856498352030960677819290055123769725708683621369333975525181581772231617603855839601047 : Int) * 535601137801 * 557311354301210296600378378835254464928831013814588515573414348055147752097117114424199491949323710110684405513541693412612927962335517093601 := rfl
  have hBridge32 : ((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) = N3.frac (915586038233676591006025313431046542457282408856498352030960677819290055123769725708683621369333975525181581772231617603855839601047) (298496595473144470130539341911282108547247341487949958193748332764755767518383410337551156856663918567749255239880208705047790781028951428646380216311401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (535601137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14154676087 : Int) * (-14154676087 : Int) * (286868578813725791115601 : Int) = (200354855127889631569 : Int) * 535601137801 * 535601137801 := rfl
  have hBridge37 : (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) = N3.frac (200354855127889631569) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082F01LogY ^ 2) = (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogY) := pow_two q11EdgeS002G018082F01LogY
  have hBridge39 : (q11EdgeS002G018082F01LogY ^ 2) = N3.frac (200354855127889631569) (286868578813725791115601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 286868578813725791115601 - (200354855127889631569 : Int) * 1) * (286868578813725791115601 : Int) = (286668223958597901484032 : Int) * 1 * 286868578813725791115601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2)) = N3.frac (286668223958597901484032) (286868578813725791115601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (298496595473144470130539341911282108547247341487949958193748332764755767518383410337551156856663918567749255239880208705047790781028951428646380216311401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (286868578813725791115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (298288119374474131415340280075748261368275536703293536382277848009034136273440555789636313166383354596549708555588234281487469540538266499405258667589632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (286668223958597901484032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (915586038233676591006025313431046542457282408856498352030960677819290055123769725708683621369333975525181581772231617603855839601047 : Int) * 286868578813725791115601 * (298288119374474131415340280075748261368275536703293536382277848009034136273440555789636313166383354596549708555588234281487469540538266499405258667589632 : Int) = (915586038233676591006025313431046542457282408856498352030960677819290055123769725708683621369333975525181581772231617603855839601047 : Int) * 298496595473144470130539341911282108547247341487949958193748332764755767518383410337551156856663918567749255239880208705047790781028951428646380216311401 * (286668223958597901484032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2))) = N3.frac (915586038233676591006025313431046542457282408856498352030960677819290055123769725708683621369333975525181581772231617603855839601047) (298288119374474131415340280075748261368275536703293536382277848009034136273440555789636313166383354596549708555588234281487469540538266499405258667589632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (298288119374474131415340280075748261368275536703293536382277848009034136273440555789636313166383354596549708555588234281487469540538266499405258667589632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (149144059687237065707670140037874130684137768351646768191138924004517068136720277894818156583191677298274854277794117140743734770269133249702629333794816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (915586038233676591006025313431046542457282408856498352030960677819290055123769725708683621369333975525181581772231617603855839601047 : Int) * (149144059687237065707670140037874130684137768351646768191138924004517068136720277894818156583191677298274854277794117140743734770269133249702629333794816 : Int) = (915586038233676591006025313431046542457282408856498352030960677819290055123769725708683621369333975525181581772231617603855839601047 : Int) * 1 * 298288119374474131415340280075748261368275536703293536382277848009034136273440555789636313166383354596549708555588234281487469540538266499405258667589632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2)))) = N3.frac (915586038233676591006025313431046542457282408856498352030960677819290055123769725708683621369333975525181581772231617603855839601047) (149144059687237065707670140037874130684137768351646768191138924004517068136720277894818156583191677298274854277794117140743734770269133249702629333794816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G018082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G018082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G018082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G018082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1042892923429 : Int) * 274877906944 - (260723230857 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G018082F01LogUp - q11EdgeS002G018082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1042892923428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (260723230857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1042892923428 : Int) = (1 : Int) * 1099511627776 * (260723230857 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082F01LogUp - q11EdgeS002G018082F01LogDown) / q11EdgeS002G018082F01LogDown) = N3.frac (1) (1042892923428) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (149144059687237065707670140037874130684137768351646768191138924004517068136720277894818156583191677298274854277794117140743734770269133249702629333794816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6380051442176252255272555990509060034821448979487111750398720637971007914737478554389443364947643973315090988550081677687370876283735144570612477056778240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-190611551674167065051554917369527928098624821078702795140651223799317856833816308468235681297510574150015402802986183339012134773992 : Int) * 149144059687237065707670140037874130684137768351646768191138924004517068136720277894818156583191677298274854277794117140743734770269133249702629333794816 - (915586038233676591006025313431046542457282408856498352030960677819290055123769725708683621369333975525181581772231617603855839601047 : Int) * 3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465) * (6380051442176252255272555990509060034821448979487111750398720637971007914737478554389443364947643973315090988550081677687370876283735144570612477056778240 : Int) = (-337297993731024573970810727505526035063385460647097793415500698171168064536543956203968486302249626543527621207142069094621302117849200419983229494766367 : Int) * 3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465 * 149144059687237065707670140037874130684137768351646768191138924004517068136720277894818156583191677298274854277794117140743734770269133249702629333794816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2))))) = N3.frac (-337297993731024573970810727505526035063385460647097793415500698171168064536543956203968486302249626543527621207142069094621302117849200419983229494766367) (6380051442176252255272555990509060034821448979487111750398720637971007914737478554389443364947643973315090988550081677687370876283735144570612477056778240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6380051442176252255272555990509060034821448979487111750398720637971007914737478554389443364947643973315090988550081677687370876283735144570612477056778240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (608449119775414681937461470652490619165558717678748297729370178029156486009357314528412186140789410907277201514251868981110656383870615441380737024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-337297993731024573970810727505526035063385460647097793415500698171168064536543956203968486302249626543527621207142069094621302117849200419983229494766367 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 6380051442176252255272555990509060034821448979487111750398720637971007914737478554389443364947643973315090988550081677687370876283735144570612477056778240) * (608449119775414681937461470652490619165558717678748297729370178029156486009357314528412186140789410907277201514251868981110656383870615441380737024000000000000000000000 : Int) = (1654811924186373157159373583704038868940504201898010235194035181547272164334658575869583340481417308660688332175517960054091876294713953222254579384650335793350870160657 : Int) * 6380051442176252255272555990509060034821448979487111750398720637971007914737478554389443364947643973315090988550081677687370876283735144570612477056778240 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2))))) + ((q11EdgeS002G018082F01LogK : Rat) * L2.lo)) = N3.frac (1654811924186373157159373583704038868940504201898010235194035181547272164334658575869583340481417308660688332175517960054091876294713953222254579384650335793350870160657) (608449119775414681937461470652490619165558717678748297729370178029156486009357314528412186140789410907277201514251868981110656383870615441380737024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (149144059687237065707670140037874130684137768351646768191138924004517068136720277894818156583191677298274854277794117140743734770269133249702629333794816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-190611551674167065051554917369527928098624821078702795140651223799317856833816308468235681297510574150015402802986183339012134773992 : Int) * 149144059687237065707670140037874130684137768351646768191138924004517068136720277894818156583191677298274854277794117140743734770269133249702629333794816 + (915586038233676591006025313431046542457282408856498352030960677819290055123769725708683621369333975525181581772231617603855839601047 : Int) * 3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465) * (57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160 : Int) = (-3035681943579221165032295298109803340495829654481974303047398828721008849765055883914863034274943950096062202409891460697201901096024458224880068960091113 : Int) * 3605451344973017020307267289087244081820380738529732125829234905492498612296671455778140746415398139184285479994806841119277750250465 * 149144059687237065707670140037874130684137768351646768191138924004517068136720277894818156583191677298274854277794117140743734770269133249702629333794816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2))))) = N3.frac (-3035681943579221165032295298109803340495829654481974303047398828721008849765055883914863034274943950096062202409891460697201901096024458224880068960091113) (57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1042892923428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3035681943579221165032295298109803340495829654481974303047398828721008849765055883914863034274943950096062202409891460697201901096024458224880068960091113 : Int) * 1042892923428 + (1 : Int) * 57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160) * (57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160 : Int) = (-3035681943524162336182594597293195052930459730847527784226941845239845753588017902357033390355925906584811840672590972684027296180666712545000236128828393 : Int) * 57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160 * 1042892923428 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2))))) + ((q11EdgeS002G018082F01LogUp - q11EdgeS002G018082F01LogDown) / q11EdgeS002G018082F01LogDown)) = N3.frac (-3035681943524162336182594597293195052930459730847527784226941845239845753588017902357033390355925906584811840672590972684027296180666712545000236128828393) (57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5476042077978732137437153235872415572490028459108734679564331602262408374084215830755709675267104698165494813628266820829995907454835538972426633216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3035681943524162336182594597293195052930459730847527784226941845239845753588017902357033390355925906584811840672590972684027296180666712545000236128828393 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160) * (5476042077978732137437153235872415572490028459108734679564331602262408374084215830755709675267104698165494813628266820829995907454835538972426633216000000000000000000000 : Int) = (14893307317682609233620037283298401626325993870876445460496901865855438611917432520202428736293097227709012058760131423526578673691970545853585032064991313995449393447527 : Int) * 57420462979586270297453003914581540313393040815384005753588485741739071232637306989504990284528795759835818896950735099186337886553616301135512293511004160 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2))))) + ((q11EdgeS002G018082F01LogUp - q11EdgeS002G018082F01LogDown) / q11EdgeS002G018082F01LogDown)) + ((q11EdgeS002G018082F01LogK : Rat) * L2.hi)) = N3.frac (14893307317682609233620037283298401626325993870876445460496901865855438611917432520202428736293097227709012058760131423526578673691970545853585032064991313995449393447527) (5476042077978732137437153235872415572490028459108734679564331602262408374084215830755709675267104698165494813628266820829995907454835538972426633216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (608449119775414681937461470652490619165558717678748297729370178029156486009357314528412186140789410907277201514251868981110656383870615441380737024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2990365000604 : Int) * 608449119775414681937461470652490619165558717678748297729370178029156486009357314528412186140789410907277201514251868981110656383870615441380737024000000000000000000000 ≤ (1654811924186373157159373583704038868940504201898010235194035181547272164334658575869583340481417308660688332175517960054091876294713953222254579384650335793350870160657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582660729787678696960525559227374759641363616250201418154772885112719358156448395552093348277657676753127694690407072314876811478693490519377974236211607850004703608832 rfl
  have hInt115 : (1654811924186373157159373583704038868940504201898010235194035181547272164334658575869583340481417308660688332175517960054091876294713953222254579384650335793350870160657 : Int) * 1099511627776 < ((2990365000604 : Int)+1) * 608449119775414681937461470652490619165558717678748297729370178029156486009357314528412186140789410907277201514251868981110656383870615441380737024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25788389987735984976935911425115859524195101428546879574597292916437127852908918976318837863131734154149506823844796666233844905177124922002762787788392149995296391167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2))))) + ((q11EdgeS002G018082F01LogK : Rat) * L2.lo))) = N3.frac (2990365000604) 1099511627776 := root129_rdn_cert (2990365000604 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5476042077978732137437153235872415572490028459108734679564331602262408374084215830755709675267104698165494813628266820829995907454835538972426633216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2990365000607 : Int)-1) * 5476042077978732137437153235872415572490028459108734679564331602262408374084215830755709675267104698165494813628266820829995907454835538972426633216000000000000000000000 < (14893307317682609233620037283298401626325993870876445460496901865855438611917432520202428736293097227709012058760131423526578673691970545853585032064991313995449393447527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65199162130646972703576132871425336711081772548788716233134352412635365577868352186377129443434548383093083376174692028886075611620316753374545541692846122280211709951 rfl
  have hInt119 : (14893307317682609233620037283298401626325993870876445460496901865855438611917432520202428736293097227709012058760131423526578673691970545853585032064991313995449393447527 : Int) * 1099511627776 ≤ (2990365000607 : Int) * 5476042077978732137437153235872415572490028459108734679564331602262408374084215830755709675267104698165494813628266820829995907454835538972426633216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5410842915848085164733577103000990235778946686559945963331197249849773008506347478569332545823670149782401730252092128801109831843215222219052087674307153877719788290048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2))))) + ((q11EdgeS002G018082F01LogUp - q11EdgeS002G018082F01LogDown) / q11EdgeS002G018082F01LogDown)) + ((q11EdgeS002G018082F01LogK : Rat) * L2.hi))) = N3.frac (2990365000607) 1099511627776 := root129_rup_cert (2990365000607 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082F01LogPositive.lo = N3.frac (747591250151) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G018082F01LogPositive.hi = N3.frac (2990365000607) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2990365000604 : Int) * 274877906944 = (747591250151 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2))))) + ((q11EdgeS002G018082F01LogK : Rat) * L2.lo))) = q11EdgeS002G018082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2990365000607 : Int) * 1099511627776 = (2990365000607 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082F01LogY * q11EdgeS002G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F01LogY) * q11EdgeS002G018082F01LogP6) / ((1 : Rat) - (q11EdgeS002G018082F01LogY ^ 2))))) + ((q11EdgeS002G018082F01LogUp - q11EdgeS002G018082F01LogDown) / q11EdgeS002G018082F01LogDown)) + ((q11EdgeS002G018082F01LogK : Rat) * L2.hi))) = q11EdgeS002G018082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082F01LogValue : QI := ⟨((747591250151 : Rat) / 274877906944), ((2990365000607 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G018082F01LogValue_exact : logI q11EdgeS002G018082F01LogArgument = q11EdgeS002G018082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082F01LogArgument q11EdgeS002G018082F01LogK q11EdgeS002G018082F01LogPositive q11EdgeS002G018082F01LogValue q11EdgeS002G018082F01LogK_exact q11EdgeS002G018082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F01LogArgument = N3.frac (93691934246182720059902749566834891080041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (93691934246182720059902749566834891080041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93691934246182720059902749566834891080040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082F01LogPositive.lo = N3.frac (747591250151) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G018082F01LogPositive.hi = N3.frac (2990365000607) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G018082F01LogValue.lo = N3.frac (747591250151) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G018082F01LogValue.hi = N3.frac (2990365000607) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747591250151 : Int) * 274877906944 = (747591250151 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G018082F01LogPositive.lo = q11EdgeS002G018082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2990365000607 : Int) * 1099511627776 = (2990365000607 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G018082F01LogPositive.hi = q11EdgeS002G018082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082F01AtanMagnitude : Rat := ((305791680194017443821 : Rat) / 13541882081250000000)
def q11EdgeS002G018082F01AtanReduced : Rat := ((13541882081250000000 : Rat) / 305791680194017443821)
def q11EdgeS002G018082F01AtanRatio : Rat := ((13541882081250000000 : Rat) / 305791680194017443821)
def q11EdgeS002G018082F01AtanDown : Rat := ((24345751985 : Rat) / 549755813888)
def q11EdgeS002G018082F01AtanUp : Rat := ((48691503971 : Rat) / 1099511627776)
def q11EdgeS002G018082F01AtanIndex : Nat := 0
theorem q11EdgeS002G018082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082F01AtanArgument = q11EdgeS002G018082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082F01AtanArgument = N3.frac (305791680194017443821) (13541882081250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (0 : Int) * 13541882081250000000 ≤ (305791680194017443821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305791680194017443821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082F01AtanMagnitude = N3.frac (305791680194017443821) (13541882081250000000) := rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305791680194017443821 : Int) * 13541882081250000000 = (305791680194017443821 : Int) * 13541882081250000000 := rfl
  have hBridge11 : q11EdgeS002G018082F01AtanArgument = q11EdgeS002G018082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082F01AtanMagnitude = q11EdgeS002G018082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G018082F01AtanMagnitude = N3.frac (305791680194017443821) (13541882081250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (1 : Int) * 13541882081250000000 < (305791680194017443821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292249798112767443820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13541882081250000000 * (305791680194017443821 : Int) = (13541882081250000000 : Int) * 1 * (305791680194017443821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082F01AtanMagnitude) = N3.frac (13541882081250000000) (305791680194017443821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082F01AtanReduced = N3.frac (13541882081250000000) (305791680194017443821) := rfl
  have hInt14 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13541882081250000000 : Int) * 305791680194017443821 = (13541882081250000000 : Int) * 305791680194017443821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082F01AtanMagnitude) = q11EdgeS002G018082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082F01AtanIndex_exact : atIdx q11EdgeS002G018082F01AtanReduced = q11EdgeS002G018082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G018082F01AtanReduced = N3.frac (13541882081250000000) (305791680194017443821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (305791680194017443821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305791680194017443820 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13541882081250000000 : Int) * 8 < (1 : Int) * 305791680194017443821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197456623544017443820 rfl
  have hBridge13 : q11EdgeS002G018082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082F01AtanIndex]
theorem q11EdgeS002G018082F01AtanRatio_exact : (q11EdgeS002G018082F01AtanReduced - (q11EdgeS002G018082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082F01AtanReduced * ((q11EdgeS002G018082F01AtanIndex : Rat) / 4)) = q11EdgeS002G018082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G018082F01AtanReduced = N3.frac (13541882081250000000) (305791680194017443821) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13541882081250000000 : Int) * 1 - (0 : Int) * 305791680194017443821) * (305791680194017443821 : Int) = (13541882081250000000 : Int) * 305791680194017443821 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082F01AtanReduced - ((q11EdgeS002G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (13541882081250000000) (305791680194017443821) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13541882081250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305791680194017443821 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082F01AtanReduced * ((q11EdgeS002G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082F01AtanReduced * ((q11EdgeS002G018082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13541882081250000000 : Int) * 1 * (305791680194017443821 : Int) = (13541882081250000000 : Int) * 305791680194017443821 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082F01AtanReduced - ((q11EdgeS002G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082F01AtanReduced * ((q11EdgeS002G018082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13541882081250000000) (305791680194017443821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082F01AtanRatio = N3.frac (13541882081250000000) (305791680194017443821) := rfl
  have hInt35 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305791680194017443821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13541882081250000000 : Int) * 305791680194017443821 = (13541882081250000000 : Int) * 305791680194017443821 := rfl
  have hBridge38 : ((q11EdgeS002G018082F01AtanReduced - ((q11EdgeS002G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082F01AtanReduced * ((q11EdgeS002G018082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082F01AtanDown_exact : rdn q11EdgeS002G018082F01AtanRatio = q11EdgeS002G018082F01AtanDown := by
  have hBridge1 : q11EdgeS002G018082F01AtanRatio = N3.frac (13541882081250000000) (305791680194017443821) := rfl
  have hInt2 : 0 < (305791680194017443821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48691503970 : Int) * 305791680194017443821 ≤ (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145863452740526530630 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 < ((48691503970 : Int)+1) * 305791680194017443821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159928227453490913190 rfl
  have hBridge5 : (rdn q11EdgeS002G018082F01AtanRatio) = N3.frac (48691503970) 1099511627776 := root129_rdn_cert (48691503970 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48691503970 : Int) * 549755813888 = (24345751985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082F01AtanRatio) = q11EdgeS002G018082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082F01AtanUp_exact : rup q11EdgeS002G018082F01AtanRatio = q11EdgeS002G018082F01AtanUp := by
  have hBridge1 : q11EdgeS002G018082F01AtanRatio = N3.frac (13541882081250000000) (305791680194017443821) := rfl
  have hInt2 : 0 < (305791680194017443821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48691503971 : Int)-1) * 305791680194017443821 < (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145863452740526530629 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 ≤ (48691503971 : Int) * 305791680194017443821 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159928227453490913191 rfl
  have hBridge5 : (rup q11EdgeS002G018082F01AtanRatio) = N3.frac (48691503971) 1099511627776 := root129_rup_cert (48691503971 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082F01AtanUp = N3.frac (48691503971) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48691503971 : Int) * 1099511627776 = (48691503971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082F01AtanRatio) = q11EdgeS002G018082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082F01AtanH0 : Rat := ((1746416724281853425899444318328053710541735658664539183874683129819065528515842621132675717653100954383113243453184548257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G018082F01AtanH1 : Rat := ((1925129799481797168223842202234528962536490536132304070920933190790003769026590175550700468344511 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G018082F01AtanH2 : Rat := ((19104881925757982167157647577314602738413891708598023841110904594427329637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G018082F01AtanH3 : Rat := ((9029269940749809548032564845118552276340624954239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G018082F01AtanH4 : Rat := ((3319211563182794047479959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G018082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082F01AtanP1 : Rat := ((592715639715131440225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G018082F01AtanP2 : Rat := ((351311829562917498635315334348282748050625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G018082F01AtanP3 : Rat := ((208228015798877870551321479416668584663017054593339267461390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G018082F01AtanP4 : Rat := ((123420001590844393360231378473123711761985651002764701602242214157195132237562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G018082F01AtanP5 : Rat := ((73152965196559874650309240877117058069779162489881241884208654310560598951404427982891661191670400390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G018082F01AtanP6 : Rat := ((43358906563537732062863106628206473221708426867430922336595366046879757497224761034565585400840028173057139689225058837890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G018082F01AtanH6_exact : hsum (-q11EdgeS002G018082F01AtanDown ^ 2) 6 0 = q11EdgeS002G018082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge8 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (-592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082F01AtanH5_exact : hsum (-q11EdgeS002G018082F01AtanDown ^ 2) 5 1 = q11EdgeS002G018082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge8 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (-592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-592715639715131440225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH6)) = q11EdgeS002G018082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F01AtanDown ^ 2) 5 0 q11EdgeS002G018082F01AtanH6 q11EdgeS002G018082F01AtanH5 q11EdgeS002G018082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e599673e2ebe52b9 : q11EdgeS002G018082F01AtanH4 = N3.frac (3319211563182794047479959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanH4_exact : hsum (-q11EdgeS002G018082F01AtanDown ^ 2) 4 2 = q11EdgeS002G018082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge8 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (-592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F01AtanH4 = N3.frac (3319211563182794047479959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e599673e2ebe52b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-592715639715131440225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-592715639715131440225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH5) = N3.frac (-592715639715131440225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-592715639715131440225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319211563182794047479959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH5)) = N3.frac (3319211563182794047479959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319211563182794047479959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319211563182794047479959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH5)) = q11EdgeS002G018082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F01AtanDown ^ 2) 4 1 q11EdgeS002G018082F01AtanH5 q11EdgeS002G018082F01AtanH4 q11EdgeS002G018082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6ada454f0f63407f : q11EdgeS002G018082F01AtanH3 = N3.frac (9029269940749809548032564845118552276340624954239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanH3_exact : hsum (-q11EdgeS002G018082F01AtanDown ^ 2) 3 3 = q11EdgeS002G018082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge8 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (-592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F01AtanH3 = N3.frac (9029269940749809548032564845118552276340624954239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ada454f0f63407f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F01AtanH4 = N3.frac (3319211563182794047479959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e599673e2ebe52b9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-592715639715131440225 : Int) * (3319211563182794047479959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1967348605021751193247865330492701111493950775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH4) = N3.frac (-1967348605021751193247865330492701111493950775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1967348605021751193247865330492701111493950775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9029269940749809548032564845118552276340624954239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH4)) = N3.frac (9029269940749809548032564845118552276340624954239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9029269940749809548032564845118552276340624954239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9029269940749809548032564845118552276340624954239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH4)) = q11EdgeS002G018082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F01AtanDown ^ 2) 3 2 q11EdgeS002G018082F01AtanH4 q11EdgeS002G018082F01AtanH3 q11EdgeS002G018082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9c5e2ad28fc99b47 : q11EdgeS002G018082F01AtanH2 = N3.frac (19104881925757982167157647577314602738413891708598023841110904594427329637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanH2_exact : hsum (-q11EdgeS002G018082F01AtanDown ^ 2) 2 4 = q11EdgeS002G018082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge8 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (-592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F01AtanH2 = N3.frac (19104881925757982167157647577314602738413891708598023841110904594427329637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c5e2ad28fc99b47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F01AtanH3 = N3.frac (9029269940749809548032564845118552276340624954239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ada454f0f63407f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-592715639715131440225 : Int) * (9029269940749809548032564845118552276340624954239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5351789509092130322299134583462363156116472451657537959922510788863775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH3) = N3.frac (-5351789509092130322299134583462363156116472451657537959922510788863775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5351789509092130322299134583462363156116472451657537959922510788863775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19104881925757982167157647577314602738413891708598023841110904594427329637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH3)) = N3.frac (19104881925757982167157647577314602738413891708598023841110904594427329637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19104881925757982167157647577314602738413891708598023841110904594427329637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19104881925757982167157647577314602738413891708598023841110904594427329637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH3)) = q11EdgeS002G018082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F01AtanDown ^ 2) 2 3 q11EdgeS002G018082F01AtanH3 q11EdgeS002G018082F01AtanH2 q11EdgeS002G018082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7e4f2974388d5ea7 : q11EdgeS002G018082F01AtanH1 = N3.frac (1925129799481797168223842202234528962536490536132304070920933190790003769026590175550700468344511) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanH1_exact : hsum (-q11EdgeS002G018082F01AtanDown ^ 2) 1 5 = q11EdgeS002G018082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge8 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (-592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F01AtanH1 = N3.frac (1925129799481797168223842202234528962536490536132304070920933190790003769026590175550700468344511) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7e4f2974388d5ea7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F01AtanH2 = N3.frac (19104881925757982167157647577314602738413891708598023841110904594427329637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c5e2ad28fc99b47
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-592715639715131440225 : Int) * (19104881925757982167157647577314602738413891708598023841110904594427329637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2264752462461538937290665441902828374543622712956826960967635018327311658284695759081727289665 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH2) = N3.frac (-2264752462461538937290665441902828374543622712956826960967635018327311658284695759081727289665) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2264752462461538937290665441902828374543622712956826960967635018327311658284695759081727289665 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1925129799481797168223842202234528962536490536132304070920933190790003769026590175550700468344511 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH2)) = N3.frac (1925129799481797168223842202234528962536490536132304070920933190790003769026590175550700468344511) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1925129799481797168223842202234528962536490536132304070920933190790003769026590175550700468344511 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1925129799481797168223842202234528962536490536132304070920933190790003769026590175550700468344511 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH2)) = q11EdgeS002G018082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F01AtanDown ^ 2) 1 4 q11EdgeS002G018082F01AtanH2 q11EdgeS002G018082F01AtanH1 q11EdgeS002G018082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0266c1c6b3bfe1a8 : q11EdgeS002G018082F01AtanH0 = N3.frac (1746416724281853425899444318328053710541735658664539183874683129819065528515842621132675717653100954383113243453184548257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanH0_exact : hsum (-q11EdgeS002G018082F01AtanDown ^ 2) 0 6 = q11EdgeS002G018082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge8 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (-592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F01AtanH0 = N3.frac (1746416724281853425899444318328053710541735658664539183874683129819065528515842621132675717653100954383113243453184548257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0266c1c6b3bfe1a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F01AtanH1 = N3.frac (1925129799481797168223842202234528962536490536132304070920933190790003769026590175550700468344511) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7e4f2974388d5ea7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-592715639715131440225 : Int) * (1925129799481797168223842202234528962536490536132304070920933190790003769026590175550700468344511 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1141054540634516123555668193515848941160937459144306742159579246040723493601663904769819283554824117942321172903354975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH1) = N3.frac (-1141054540634516123555668193515848941160937459144306742159579246040723493601663904769819283554824117942321172903354975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1141054540634516123555668193515848941160937459144306742159579246040723493601663904769819283554824117942321172903354975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746416724281853425899444318328053710541735658664539183874683129819065528515842621132675717653100954383113243453184548257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH1)) = N3.frac (1746416724281853425899444318328053710541735658664539183874683129819065528515842621132675717653100954383113243453184548257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746416724281853425899444318328053710541735658664539183874683129819065528515842621132675717653100954383113243453184548257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746416724281853425899444318328053710541735658664539183874683129819065528515842621132675717653100954383113243453184548257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082F01AtanDown ^ 2)) * q11EdgeS002G018082F01AtanH1)) = q11EdgeS002G018082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F01AtanDown ^ 2) 0 5 q11EdgeS002G018082F01AtanH1 q11EdgeS002G018082F01AtanH0 q11EdgeS002G018082F01AtanH1_exact hBridge33
theorem q11EdgeS002G018082F01AtanP0_exact : (q11EdgeS002G018082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G018082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df1be9481aa99db5 : q11EdgeS002G018082F01AtanP1 = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanP1_exact : (q11EdgeS002G018082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G018082F01AtanP1 = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_df1be9481aa99db5
  have hBridge2 : q11EdgeS002G018082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge10 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (592715639715131440225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F01AtanP0 * (q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (592715639715131440225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (592715639715131440225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F01AtanP0 * (q11EdgeS002G018082F01AtanDown ^ 2)) = q11EdgeS002G018082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01AtanDown ^ 2) 0 q11EdgeS002G018082F01AtanP0 q11EdgeS002G018082F01AtanP1 q11EdgeS002G018082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4729ea470f0657cf : q11EdgeS002G018082F01AtanP2 = N3.frac (351311829562917498635315334348282748050625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanP2_exact : (q11EdgeS002G018082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G018082F01AtanP2 = N3.frac (351311829562917498635315334348282748050625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4729ea470f0657cf
  have hBridge2 : q11EdgeS002G018082F01AtanP1 = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_df1be9481aa99db5
  have hBridge3 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge10 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (592715639715131440225 : Int) * (592715639715131440225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (351311829562917498635315334348282748050625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F01AtanP1 * (q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (351311829562917498635315334348282748050625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351311829562917498635315334348282748050625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (351311829562917498635315334348282748050625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F01AtanP1 * (q11EdgeS002G018082F01AtanDown ^ 2)) = q11EdgeS002G018082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01AtanDown ^ 2) 1 q11EdgeS002G018082F01AtanP1 q11EdgeS002G018082F01AtanP2 q11EdgeS002G018082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b710a8dabdb49648 : q11EdgeS002G018082F01AtanP3 = N3.frac (208228015798877870551321479416668584663017054593339267461390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanP3_exact : (q11EdgeS002G018082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G018082F01AtanP3 = N3.frac (208228015798877870551321479416668584663017054593339267461390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b710a8dabdb49648
  have hBridge2 : q11EdgeS002G018082F01AtanP2 = N3.frac (351311829562917498635315334348282748050625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4729ea470f0657cf
  have hBridge3 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge10 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351311829562917498635315334348282748050625 : Int) * (592715639715131440225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (208228015798877870551321479416668584663017054593339267461390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F01AtanP2 * (q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (208228015798877870551321479416668584663017054593339267461390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208228015798877870551321479416668584663017054593339267461390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (208228015798877870551321479416668584663017054593339267461390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F01AtanP2 * (q11EdgeS002G018082F01AtanDown ^ 2)) = q11EdgeS002G018082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01AtanDown ^ 2) 2 q11EdgeS002G018082F01AtanP2 q11EdgeS002G018082F01AtanP3 q11EdgeS002G018082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2feb5a2920708f79 : q11EdgeS002G018082F01AtanP4 = N3.frac (123420001590844393360231378473123711761985651002764701602242214157195132237562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanP4_exact : (q11EdgeS002G018082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G018082F01AtanP4 = N3.frac (123420001590844393360231378473123711761985651002764701602242214157195132237562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2feb5a2920708f79
  have hBridge2 : q11EdgeS002G018082F01AtanP3 = N3.frac (208228015798877870551321479416668584663017054593339267461390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b710a8dabdb49648
  have hBridge3 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge10 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208228015798877870551321479416668584663017054593339267461390625 : Int) * (592715639715131440225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (123420001590844393360231378473123711761985651002764701602242214157195132237562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F01AtanP3 * (q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (123420001590844393360231378473123711761985651002764701602242214157195132237562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123420001590844393360231378473123711761985651002764701602242214157195132237562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (123420001590844393360231378473123711761985651002764701602242214157195132237562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F01AtanP3 * (q11EdgeS002G018082F01AtanDown ^ 2)) = q11EdgeS002G018082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01AtanDown ^ 2) 3 q11EdgeS002G018082F01AtanP3 q11EdgeS002G018082F01AtanP4 q11EdgeS002G018082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec9f49ea65417b18 : q11EdgeS002G018082F01AtanP5 = N3.frac (73152965196559874650309240877117058069779162489881241884208654310560598951404427982891661191670400390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanP5_exact : (q11EdgeS002G018082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G018082F01AtanP5 = N3.frac (73152965196559874650309240877117058069779162489881241884208654310560598951404427982891661191670400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec9f49ea65417b18
  have hBridge2 : q11EdgeS002G018082F01AtanP4 = N3.frac (123420001590844393360231378473123711761985651002764701602242214157195132237562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2feb5a2920708f79
  have hBridge3 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge10 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123420001590844393360231378473123711761985651002764701602242214157195132237562890625 : Int) * (592715639715131440225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (73152965196559874650309240877117058069779162489881241884208654310560598951404427982891661191670400390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F01AtanP4 * (q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (73152965196559874650309240877117058069779162489881241884208654310560598951404427982891661191670400390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73152965196559874650309240877117058069779162489881241884208654310560598951404427982891661191670400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (73152965196559874650309240877117058069779162489881241884208654310560598951404427982891661191670400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F01AtanP4 * (q11EdgeS002G018082F01AtanDown ^ 2)) = q11EdgeS002G018082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01AtanDown ^ 2) 4 q11EdgeS002G018082F01AtanP4 q11EdgeS002G018082F01AtanP5 q11EdgeS002G018082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b28a768d8c34dc02 : q11EdgeS002G018082F01AtanP6 = N3.frac (43358906563537732062863106628206473221708426867430922336595366046879757497224761034565585400840028173057139689225058837890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanP6_exact : (q11EdgeS002G018082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G018082F01AtanP6 = N3.frac (43358906563537732062863106628206473221708426867430922336595366046879757497224761034565585400840028173057139689225058837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b28a768d8c34dc02
  have hBridge2 : q11EdgeS002G018082F01AtanP5 = N3.frac (73152965196559874650309240877117058069779162489881241884208654310560598951404427982891661191670400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec9f49ea65417b18
  have hBridge3 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24345751985 : Int) * (24345751985 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (592715639715131440225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F01AtanDown ^ 2) = (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanDown) := pow_two q11EdgeS002G018082F01AtanDown
  have hBridge10 : (q11EdgeS002G018082F01AtanDown ^ 2) = N3.frac (592715639715131440225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73152965196559874650309240877117058069779162489881241884208654310560598951404427982891661191670400390625 : Int) * (592715639715131440225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (43358906563537732062863106628206473221708426867430922336595366046879757497224761034565585400840028173057139689225058837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F01AtanP5 * (q11EdgeS002G018082F01AtanDown ^ 2)) = N3.frac (43358906563537732062863106628206473221708426867430922336595366046879757497224761034565585400840028173057139689225058837890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43358906563537732062863106628206473221708426867430922336595366046879757497224761034565585400840028173057139689225058837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (43358906563537732062863106628206473221708426867430922336595366046879757497224761034565585400840028173057139689225058837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F01AtanP5 * (q11EdgeS002G018082F01AtanDown ^ 2)) = q11EdgeS002G018082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F01AtanDown ^ 2) 5 q11EdgeS002G018082F01AtanP5 q11EdgeS002G018082F01AtanP6 q11EdgeS002G018082F01AtanP5_exact hBridge19
def q11EdgeS002G018082F01AtanSeries : QI := ⟨((167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315 : Rat) / (9009 * 2 ^ 507)), ((167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G018082F01AtanShifted : QI := ⟨((167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315 : Rat) / (9009 * 2 ^ 507)), ((167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G018082F01AtanPositive : QI := ⟨((549531798894942873141109529671948835164776763930919694867321365520769758561767263418858114205119593887547363022357651540397663424864707529057860853460032537816251702444971 : Rat) / (859165191650390625 * 2 ^ 507)), ((549531798895270277785797523632369362204436572951844692384408054119134125047986677197447250031270871671793215259562832515882228425446399158518869249425336604078607458368597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G018082F01AtanValue : QI := ⟨((839224557477 : Rat) / 549755813888), ((419612278739 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_453ebd880986476d : q11EdgeS002G018082F01AtanSeries.lo = N3.frac (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3de411711d75b78d : q11EdgeS002G018082F01AtanSeries.hi = N3.frac (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanSeries_exact : atser q11EdgeS002G018082F01AtanRatio = q11EdgeS002G018082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082F01AtanRatio q11EdgeS002G018082F01AtanDown q11EdgeS002G018082F01AtanUp q11EdgeS002G018082F01AtanH0 q11EdgeS002G018082F01AtanP6 q11EdgeS002G018082F01AtanSeries
    q11EdgeS002G018082F01AtanDown_exact q11EdgeS002G018082F01AtanUp_exact q11EdgeS002G018082F01AtanH0_exact q11EdgeS002G018082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F01AtanDown = N3.frac (24345751985) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G018082F01AtanUp = N3.frac (48691503971) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082F01AtanH0 = N3.frac (1746416724281853425899444318328053710541735658664539183874683129819065528515842621132675717653100954383113243453184548257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0266c1c6b3bfe1a8
  have hBridge7 : q11EdgeS002G018082F01AtanP6 = N3.frac (43358906563537732062863106628206473221708426867430922336595366046879757497224761034565585400840028173057139689225058837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b28a768d8c34dc02
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24345751985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24345751985 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (24345751985 : Int) * (1746416724281853425899444318328053710541735658664539183874683129819065528515842621132675717653100954383113243453184548257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (42517828431822130743070446923332185504608076337277487284927346799038527281709649597388442801414282101578073697280155970299186040145 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanH0) = N3.frac (42517828431822130743070446923332185504608076337277487284927346799038527281709649597388442801414282101578073697280155970299186040145) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24345751985 : Int) * (43358906563537732062863106628206473221708426867430922336595366046879757497224761034565585400840028173057139689225058837890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1055605185536678268991847622976924402427257278498983709326547471077624459144378357948425754385188136561661782107373259314317476806640625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanP6) = N3.frac (1055605185536678268991847622976924402427257278498983709326547471077624459144378357948425754385188136561661782107373259314317476806640625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1055605185536678268991847622976924402427257278498983709326547471077624459144378357948425754385188136561661782107373259314317476806640625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1055605185536678268991847622976924402427257278498983709326547471077624459144378357948425754385188136561661782107373259314317476806640625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanP6) / (13 : Rat)) = N3.frac (1055605185536678268991847622976924402427257278498983709326547471077624459144378357948425754385188136561661782107373259314317476806640625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((42517828431822130743070446923332185504608076337277487284927346799038527281709649597388442801414282101578073697280155970299186040145 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1055605185536678268991847622976924402427257278498983709326547471077624459144378357948425754385188136561661782107373259314317476806640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanH0) - ((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanP6) / (13 : Rat))) = N3.frac (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((42517828431822130743070446923332185504608076337277487284927346799038527281709649597388442801414282101578073697280155970299186040145 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1055605185536678268991847622976924402427257278498983709326547471077624459144378357948425754385188136561661782107373259314317476806640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (167052926901817947559818099115407981316290015243436117054604892110922830775312819730000110895338927117448701560736587914878970031977240148453874548777118565 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanH0) + ((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanP6) / (13 : Rat))) = N3.frac (167052926901817947559818099115407981316290015243436117054604892110922830775312819730000110895338927117448701560736587914878970031977240148453874548777118565) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48691503971 : Int) * 549755813888 - (24345751985 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G018082F01AtanUp - q11EdgeS002G018082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((167052926901817947559818099115407981316290015243436117054604892110922830775312819730000110895338927117448701560736587914878970031977240148453874548777118565 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanH0) + ((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G018082F01AtanUp - q11EdgeS002G018082F01AtanDown)) = N3.frac (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082F01AtanSeries.lo = N3.frac (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_453ebd880986476d
  have hBridge52 : q11EdgeS002G018082F01AtanSeries.hi = N3.frac (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3de411711d75b78d
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanH0) - ((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanP6) / (13 : Rat))) = q11EdgeS002G018082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanH0) + ((q11EdgeS002G018082F01AtanDown * q11EdgeS002G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G018082F01AtanUp - q11EdgeS002G018082F01AtanDown)) = q11EdgeS002G018082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d7b6607f575103ca : q11EdgeS002G018082F01AtanShifted.lo = N3.frac (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af8c27f6671d13dc : q11EdgeS002G018082F01AtanShifted.hi = N3.frac (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanShifted_exact : atanS q11EdgeS002G018082F01AtanReduced = q11EdgeS002G018082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082F01AtanReduced q11EdgeS002G018082F01AtanRatio q11EdgeS002G018082F01AtanIndex q11EdgeS002G018082F01AtanSeries q11EdgeS002G018082F01AtanShifted
    q11EdgeS002G018082F01AtanIndex_exact q11EdgeS002G018082F01AtanRatio_exact q11EdgeS002G018082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F01AtanSeries.lo = N3.frac (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_453ebd880986476d
  have hBridge5 : q11EdgeS002G018082F01AtanSeries.hi = N3.frac (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3de411711d75b78d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082F01AtanSeries.lo) = N3.frac (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082F01AtanSeries.hi) = N3.frac (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082F01AtanShifted.lo = N3.frac (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7b6607f575103ca
  have hBridge17 : q11EdgeS002G018082F01AtanShifted.hi = N3.frac (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af8c27f6671d13dc
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082F01AtanSeries.lo) = q11EdgeS002G018082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082F01AtanSeries.hi) = q11EdgeS002G018082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_60e5aa3d3f4378b5 : q11EdgeS002G018082F01AtanPositive.lo = N3.frac (549531798894942873141109529671948835164776763930919694867321365520769758561767263418858114205119593887547363022357651540397663424864707529057860853460032537816251702444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f76e36e05f66708f : q11EdgeS002G018082F01AtanPositive.hi = N3.frac (549531798895270277785797523632369362204436572951844692384408054119134125047986677197447250031270871671793215259562832515882228425446399158518869249425336604078607458368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F01AtanPositive_exact : atanP q11EdgeS002G018082F01AtanMagnitude = q11EdgeS002G018082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082F01AtanMagnitude q11EdgeS002G018082F01AtanReduced q11EdgeS002G018082F01AtanShifted q11EdgeS002G018082F01AtanPositive
    q11EdgeS002G018082F01AtanReduced_exact q11EdgeS002G018082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F01AtanMagnitude = N3.frac (305791680194017443821) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (1 : Int) * 13541882081250000000 < (305791680194017443821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292249798112767443820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082F01AtanShifted.lo = N3.frac (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7b6607f575103ca
  have hBridge24 : q11EdgeS002G018082F01AtanShifted.hi = N3.frac (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af8c27f6671d13dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (167052926905251032604959306880607787156525200210292699167308593905123287934646923000877463003696329178300630170133423952778475923782060804324810603748354917 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549531798894942873141109529671948835164776763930919694867321365520769758561767263418858114205119593887547363022357651540397663424864707529057860853460032537816251702444971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082F01AtanShifted.hi) = N3.frac (549531798894942873141109529671948835164776763930919694867321365520769758561767263418858114205119593887547363022357651540397663424864707529057860853460032537816251702444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (167052926901817946096749311961571900493589209797418895290426304111331409648718024816412610521230523000930605982865830640415740031157902738809851694773212315 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549531798895270277785797523632369362204436572951844692384408054119134125047986677197447250031270871671793215259562832515882228425446399158518869249425336604078607458368597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082F01AtanShifted.lo) = N3.frac (549531798895270277785797523632369362204436572951844692384408054119134125047986677197447250031270871671793215259562832515882228425446399158518869249425336604078607458368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082F01AtanPositive.lo = N3.frac (549531798894942873141109529671948835164776763930919694867321365520769758561767263418858114205119593887547363022357651540397663424864707529057860853460032537816251702444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60e5aa3d3f4378b5
  have hBridge46 : q11EdgeS002G018082F01AtanPositive.hi = N3.frac (549531798895270277785797523632369362204436572951844692384408054119134125047986677197447250031270871671793215259562832515882228425446399158518869249425336604078607458368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f76e36e05f66708f
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (549531798894942873141109529671948835164776763930919694867321365520769758561767263418858114205119593887547363022357651540397663424864707529057860853460032537816251702444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549531798894942873141109529671948835164776763930919694867321365520769758561767263418858114205119593887547363022357651540397663424864707529057860853460032537816251702444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082F01AtanShifted.hi) = q11EdgeS002G018082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (549531798895270277785797523632369362204436572951844692384408054119134125047986677197447250031270871671793215259562832515882228425446399158518869249425336604078607458368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549531798895270277785797523632369362204436572951844692384408054119134125047986677197447250031270871671793215259562832515882228425446399158518869249425336604078607458368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082F01AtanShifted.lo) = q11EdgeS002G018082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082F01AtanValue_exact : atanI q11EdgeS002G018082F01AtanArgument = q11EdgeS002G018082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082F01AtanArgument q11EdgeS002G018082F01AtanMagnitude q11EdgeS002G018082F01AtanPositive q11EdgeS002G018082F01AtanValue
    q11EdgeS002G018082F01AtanMagnitude_exact q11EdgeS002G018082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F01AtanArgument = N3.frac (305791680194017443821) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (0 : Int) * 13541882081250000000 ≤ (305791680194017443821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305791680194017443821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082F01AtanPositive.lo = N3.frac (549531798894942873141109529671948835164776763930919694867321365520769758561767263418858114205119593887547363022357651540397663424864707529057860853460032537816251702444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60e5aa3d3f4378b5
  have hBridge10 : q11EdgeS002G018082F01AtanPositive.hi = N3.frac (549531798895270277785797523632369362204436572951844692384408054119134125047986677197447250031270871671793215259562832515882228425446399158518869249425336604078607458368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f76e36e05f66708f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678449114954 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (549531798894942873141109529671948835164776763930919694867321365520769758561767263418858114205119593887547363022357651540397663424864707529057860853460032537816251702444971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 163878798766826673935240342954943933508458185927112793946650946390828589925611744087990035145264642658329210129533284032334277052340170257907106524130385742201263275114496 rfl
  have hInt13 : (549531798894942873141109529671948835164776763930919694867321365520769758561767263418858114205119593887547363022357651540397663424864707529057860853460032537816251702444971 : Int) * 1099511627776 < ((1678449114954 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 196106259662572033424974817918100997672202558613926887308902910239763077210737292349307087190722546694360464398117944968178885352712094219844806379344814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G018082F01AtanPositive.lo) = N3.frac (1678449114954) 1099511627776 := root129_rdn_cert (1678449114954 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678449114956 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (549531798895270277785797523632369362204436572951844692384408054119134125047986677197447250031270871671793215259562832515882228425446399158518869249425336604078607458368597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 163878954159747117641055784942078128210330306606816466780321576178366038778286296571442898587780975211479338857583669184675265019635084750369418335569727210190240871350271 rfl
  have hInt17 : (549531798895270277785797523632369362204436572951844692384408054119134125047986677197447250031270871671793215259562832515882228425446399158518869249425336604078607458368597 : Int) * 1099511627776 ≤ (1678449114956 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 196106104269651589719159375930966802970330437934223214475232280452225628358062739865854223748206214141210335670067559815837897385417179727382494567905472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G018082F01AtanPositive.hi) = N3.frac (1678449114956) 1099511627776 := root129_rup_cert (1678449114956 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082F01AtanValue.lo = N3.frac (839224557477) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G018082F01AtanValue.hi = N3.frac (419612278739) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678449114954 : Int) * 549755813888 = (839224557477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082F01AtanPositive.lo) = q11EdgeS002G018082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678449114956 : Int) * 274877906944 = (419612278739 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082F01AtanPositive.hi) = q11EdgeS002G018082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082F01 : EV := ⟨⟨((914582231871 : Rat) / 549755813888), ((1829164463749 : Rat) / 1099511627776)⟩, ⟨((747591250151 : Rat) / 549755813888), ((2990365000607 : Rat) / 2199023255552)⟩, ⟨((839224557477 : Rat) / 549755813888), ((419612278739 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G018082F01AtU_exact : edge q11EdgeS002G018082F01U q11EdgeS002G018082Y = q11EdgeS002G018082F01 := by
  refine q11Edge082_exact q11EdgeS002G018082F01U q11EdgeS002G018082Y q11EdgeS002G018082F01LogArgument q11EdgeS002G018082F01AtanArgument q11EdgeS002G018082F01LogValue q11EdgeS002G018082F01AtanValue q11EdgeS002G018082F01
    q11EdgeS002G018082F01LogArgument_exact q11EdgeS002G018082F01AtanArgument_exact q11EdgeS002G018082F01LogValue_exact q11EdgeS002G018082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F01U = N3.frac (305791680194017443821) (78572607196634645000) := rfl
  have hBridge5 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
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
  have hInt17 : 0 < (78572607196634645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78572607196634644999 rfl
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (305791680194017443821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305791680194017443821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082F01LogValue.lo = N3.frac (747591250151) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G018082F01LogValue.hi = N3.frac (2990365000607) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747591250151 : Int) * (549755813888 : Int) = (747591250151 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.lo) = N3.frac (747591250151) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2990365000607 : Int) * (2199023255552 : Int) = (2990365000607 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.hi) = N3.frac (2990365000607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082F01AtanValue.lo = N3.frac (839224557477) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G018082F01AtanValue.hi = N3.frac (419612278739) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747591250151 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (197835436263 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.lo) - (1 : Rat)) = N3.frac (197835436263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305791680194017443821 : Int) * (197835436263 : Int) * (43195747618688005316552949760000 : Int) = (60496430456779217480959628680923 : Int) * 78572607196634645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.lo) - (1 : Rat))) = N3.frac (60496430456779217480959628680923) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (839224557477 : Int) * (539946845233600066456911872 : Int) = (142058499963034337612578125 : Int) * 15714521439326929 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082F01AtanValue.lo) = N3.frac (142058499963034337612578125) (539946845233600066456911872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((60496430456779217480959628680923 : Int) * 539946845233600066456911872 + (142058499963034337612578125 : Int) * 43195747618688005316552949760000) * (43195747618688005316552949760000 : Int) = (71861110453821964489965878680923 : Int) * 43195747618688005316552949760000 * 539946845233600066456911872 := rfl
  have hBridge57 : ((q11EdgeS002G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F01AtanValue.lo)) = N3.frac (71861110453821964489965878680923) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2990365000607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (791341745055 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.hi) - (1 : Rat)) = N3.frac (791341745055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305791680194017443821 : Int) * (791341745055 : Int) * (34556598094950404253242359808000 : Int) = (48397144365606848992884113411031 : Int) * 78572607196634645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.hi) - (1 : Rat))) = N3.frac (48397144365606848992884113411031) (34556598094950404253242359808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269973422616800033228455936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (419612278739 : Int) * (269973422616800033228455936 : Int) = (71029249981601805569296875 : Int) * 15714521439326929 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082F01AtanValue.hi) = N3.frac (71029249981601805569296875) (269973422616800033228455936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269973422616800033228455936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((48397144365606848992884113411031 : Int) * 269973422616800033228455936 + (71029249981601805569296875 : Int) * 34556598094950404253242359808000) * (34556598094950404253242359808000 : Int) = (57488888363251880105754113411031 : Int) * 34556598094950404253242359808000 * 269973422616800033228455936 := rfl
  have hBridge77 : ((q11EdgeS002G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F01AtanValue.hi)) = N3.frac (57488888363251880105754113411031) (34556598094950404253242359808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43195747618688005316552949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1829164463742 : Int) * 43195747618688005316552949760000 ≤ (71861110453821964489965878680923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499514404231583461115846197248 rfl
  have hInt80 : (71861110453821964489965878680923 : Int) * 1099511627776 < ((1829164463742 : Int)+1) * 43195747618688005316552949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42696233214456421855437103562751 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F01AtanValue.lo))) = N3.frac (1829164463742) 1099511627776 := root129_rdn_cert (1829164463742 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34556598094950404253242359808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1829164463749 : Int)-1) * 34556598094950404253242359808000 < (57488888363251880105754113411031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6704493232216792092018324013055 rfl
  have hInt84 : (57488888363251880105754113411031 : Int) * 1099511627776 ≤ (1829164463749 : Int) * 34556598094950404253242359808000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27852104862733612161224035794944 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F01AtanValue.hi))) = N3.frac (1829164463749) 1099511627776 := root129_rup_cert (1829164463749 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082F01.g.lo = N3.frac (914582231871) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1829164463742 : Int) * 549755813888 = (914582231871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F01AtanValue.lo))) = q11EdgeS002G018082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082F01.g.hi = N3.frac (1829164463749) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1829164463749 : Int) * 1099511627776 = (1829164463749 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F01AtanValue.hi))) = q11EdgeS002G018082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082F01.l.lo = N3.frac (747591250151) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747591250151 : Int) * 549755813888 = (747591250151 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.lo) = q11EdgeS002G018082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082F01.l.hi = N3.frac (2990365000607) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2990365000607 : Int) * 2199023255552 = (2990365000607 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F01LogValue.hi) = q11EdgeS002G018082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082F01.a.lo = N3.frac (839224557477) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839224557477 : Int) * 549755813888 = (839224557477 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G018082F01AtanValue.lo = q11EdgeS002G018082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082F01.a.hi = N3.frac (419612278739) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419612278739 : Int) * 274877906944 = (419612278739 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G018082F01AtanValue.hi = q11EdgeS002G018082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082F01_exact : edge (q11EdgeS002G018082X + frequencyEdge 1) q11EdgeS002G018082Y = q11EdgeS002G018082F01 := by
  rw [q11EdgeS002G018082F01U_exact]
  exact q11EdgeS002G018082F01AtU_exact

end Li2Lean.P0.Q11Data
end
