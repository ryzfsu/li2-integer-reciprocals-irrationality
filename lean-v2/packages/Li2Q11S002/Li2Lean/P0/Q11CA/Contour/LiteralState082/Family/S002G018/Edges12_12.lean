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
def q11EdgeS002G018082F03U : Rat := ((462936894587286733821 : Rat) / 78572607196634645000)
def q11EdgeS002G018082F03LogArgument : Rat := ((214493950940423109061504254170138105260041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082F03AtanArgument : Rat := ((154312298195762244607 : Rat) / 4513960693750000000)
theorem q11EdgeS002G018082F03U_exact : q11EdgeS002G018082X + frequencyEdge 3 = q11EdgeS002G018082F03U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 2 + (7 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (462936894587286733821 : Int) * 78572607196634645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G018082X + frequencyEdge 3) = N3.frac (462936894587286733821) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082F03U = N3.frac (462936894587286733821) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (462936894587286733821 : Int) * 78572607196634645000 = (462936894587286733821 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X + frequencyEdge 3) = q11EdgeS002G018082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082F03LogArgument_exact : q11EdgeS002G018082F03U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082F03LogArgument := by
  have hBridge1 : q11EdgeS002G018082F03U = N3.frac (462936894587286733821) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462936894587286733821 : Int) * (462936894587286733821 : Int) * (6173654601676642407004213614276025000000 : Int) = (214310568370120629229902691670138105260041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082F03U * q11EdgeS002G018082F03U) = N3.frac (214310568370120629229902691670138105260041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03U ^ 2) = (q11EdgeS002G018082F03U * q11EdgeS002G018082F03U) := pow_two q11EdgeS002G018082F03U
  have hBridge8 : (q11EdgeS002G018082F03U ^ 2) = N3.frac (214310568370120629229902691670138105260041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((214310568370120629229902691670138105260041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (214493950940423109061504254170138105260041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082F03U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (214493950940423109061504254170138105260041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082F03LogArgument = N3.frac (214493950940423109061504254170138105260041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214493950940423109061504254170138105260041 : Int) * 6173654601676642407004213614276025000000 = (214493950940423109061504254170138105260041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082F03U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082F03AtanArgument_exact : q11EdgeS002G018082F03U / q11EdgeS002G018082Y = q11EdgeS002G018082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G018082F03U = N3.frac (462936894587286733821) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (462936894587286733821 : Int) * 15714521439326929 * (4513960693750000000 : Int) = (154312298195762244607 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082F03U / q11EdgeS002G018082Y) = N3.frac (154312298195762244607) (4513960693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082F03AtanArgument = N3.frac (154312298195762244607) (4513960693750000000) := rfl
  have hInt10 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (154312298195762244607 : Int) * 4513960693750000000 = (154312298195762244607 : Int) * 4513960693750000000 := rfl
  have hBridge13 : (q11EdgeS002G018082F03U / q11EdgeS002G018082Y) = q11EdgeS002G018082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082F03LogK : Int := 5
def q11EdgeS002G018082F03LogDown : Rat := ((1193775245189 : Rat) / 1099511627776)
def q11EdgeS002G018082F03LogUp : Rat := ((596887622595 : Rat) / 549755813888)
def q11EdgeS002G018082F03LogY : Rat := ((94263617413 : Rat) / 2293286872965)
theorem q11EdgeS002G018082F03LogK_exact : logRed q11EdgeS002G018082F03LogArgument = q11EdgeS002G018082F03LogK := by
  have hBridge1 : q11EdgeS002G018082F03LogArgument = N3.frac (214493950940423109061504254170138105260041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2238335876733874484416360744117091362439 : Int) * 214493950940423109061504254170138105260041 + (77767471086243856496277968205532247350603 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082F03LogArgument.num = (214493950940423109061504254170138105260041 : Int) ∧ q11EdgeS002G018082F03LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (-2238335876733874484416360744117091362439) (77767471086243856496277968205532247350603) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 214493950940423109061504254170138105260041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (214493950940423109061504254170138105260041 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 214493950940423109061504254170138105260041 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6173654601676642407004213614276025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6173654601676642407004213614276025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6173654601676642407004213614276025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197556947253652557024134835656832800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214493950940423109061504254170138105260041 : Int) * 1 * (197556947253652557024134835656832800000000 : Int) = (214493950940423109061504254170138105260041 : Int) * 6173654601676642407004213614276025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082F03LogArgument / pow2z (5 : Int)) = N3.frac (214493950940423109061504254170138105260041) (197556947253652557024134835656832800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (197556947253652557024134835656832800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197556947253652557024134835656832799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (214493950940423109061504254170138105260041 : Int) * 3 ≤ (4 : Int) * 197556947253652557024134835656832800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146745936193340900912026580116916884219877 rfl
  have hBridge42 : (q11EdgeS002G018082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (197556947253652557024134835656832800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197556947253652557024134835656832799999999 rfl
  have hInt45 : (2 : Int) * 197556947253652557024134835656832800000000 ≤ (214493950940423109061504254170138105260041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248367958313964213136243091196748715780123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G018082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G018082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214493950940423109061504254170138105260041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G018082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G018082F03LogDown_exact : rdn (q11EdgeS002G018082F03LogArgument / pow2z q11EdgeS002G018082F03LogK) = q11EdgeS002G018082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G018082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F03LogArgument = N3.frac (214493950940423109061504254170138105260041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197556947253652557024134835656832800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214493950940423109061504254170138105260041 : Int) * 1 * (197556947253652557024134835656832800000000 : Int) = (214493950940423109061504254170138105260041 : Int) * 6173654601676642407004213614276025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F03LogArgument / pow2z q11EdgeS002G018082F03LogK) = N3.frac (214493950940423109061504254170138105260041) (197556947253652557024134835656832800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197556947253652557024134835656832800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193775245189 : Int) * 197556947253652557024134835656832800000000 ≤ (214493950940423109061504254170138105260041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90677205077950574925588482014708478498816 rfl
  have hInt18 : (214493950940423109061504254170138105260041 : Int) * 1099511627776 < ((1193775245189 : Int)+1) * 197556947253652557024134835656832800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106879742175701982098546353642124321501183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082F03LogArgument / pow2z q11EdgeS002G018082F03LogK)) = N3.frac (1193775245189) 1099511627776 := root129_rdn_cert (1193775245189 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082F03LogDown = N3.frac (1193775245189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193775245189 : Int) * 1099511627776 = (1193775245189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082F03LogArgument / pow2z q11EdgeS002G018082F03LogK)) = q11EdgeS002G018082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082F03LogUp_exact : rup (q11EdgeS002G018082F03LogArgument / pow2z q11EdgeS002G018082F03LogK) = q11EdgeS002G018082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G018082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F03LogArgument = N3.frac (214493950940423109061504254170138105260041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197556947253652557024134835656832800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214493950940423109061504254170138105260041 : Int) * 1 * (197556947253652557024134835656832800000000 : Int) = (214493950940423109061504254170138105260041 : Int) * 6173654601676642407004213614276025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F03LogArgument / pow2z q11EdgeS002G018082F03LogK) = N3.frac (214493950940423109061504254170138105260041) (197556947253652557024134835656832800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197556947253652557024134835656832800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193775245190 : Int)-1) * 197556947253652557024134835656832800000000 < (214493950940423109061504254170138105260041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90677205077950574925588482014708478498815 rfl
  have hInt18 : (214493950940423109061504254170138105260041 : Int) * 1099511627776 ≤ (1193775245190 : Int) * 197556947253652557024134835656832800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106879742175701982098546353642124321501184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082F03LogArgument / pow2z q11EdgeS002G018082F03LogK)) = N3.frac (1193775245190) 1099511627776 := root129_rup_cert (1193775245190 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082F03LogUp = N3.frac (596887622595) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193775245190 : Int) * 549755813888 = (596887622595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082F03LogArgument / pow2z q11EdgeS002G018082F03LogK)) = q11EdgeS002G018082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082F03LogY_exact : logCoordinate q11EdgeS002G018082F03LogDown = q11EdgeS002G018082F03LogY := by
  have hBridge1 : q11EdgeS002G018082F03LogDown = N3.frac (1193775245189) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1193775245189 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (94263617413 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082F03LogDown - (1 : Rat)) = N3.frac (94263617413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1193775245189 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2293286872965 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082F03LogDown + (1 : Rat)) = N3.frac (2293286872965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94263617413 : Int) * 1099511627776 * (2293286872965 : Int) = (94263617413 : Int) * 1099511627776 * (2293286872965 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082F03LogDown - (1 : Rat)) / (q11EdgeS002G018082F03LogDown + (1 : Rat))) = N3.frac (94263617413) (2293286872965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082F03LogDown = ((q11EdgeS002G018082F03LogDown - (1 : Rat)) / (q11EdgeS002G018082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082F03LogDown = N3.frac (94263617413) (2293286872965) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt23 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94263617413 : Int) * 2293286872965 = (94263617413 : Int) * 2293286872965 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082F03LogDown = q11EdgeS002G018082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082F03LogH0 : Rat := ((14760465308493744086312753412390522941774096804328000547021838117864800892818449549565547620988141084527940403110317561013708 : Rat) / 14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625)
def q11EdgeS002G018082F03LogH1 : Rat := ((935961150900352567844731928274869256759910453570755002237904994649676456693357850690495555386817907 : Rat) / 2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625)
def q11EdgeS002G018082F03LogH2 : Rat := ((106801223010455537976455674416446842340428870987082494277215404810059128928 : Rat) / 533361595262296277594507656739650446765844403760228261269072561401817390625)
def q11EdgeS002G018082F03LogH3 : Rat := ((101549102299451996584900628106590118975009487782509 : Rat) / 709909537500845370869070711378035920087015421349375)
def q11EdgeS002G018082F03LogH4 : Rat := ((2145584524628130683633948 : Rat) / 19283603832949822842267825)
def q11EdgeS002G018082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082F03LogP1 : Rat := ((8885629567784436812569 : Rat) / 5259164681713588047891225)
def q11EdgeS002G018082F03LogP2 : Rat := ((78954412815885037360028028368159412436379761 : Rat) / 27658813149383585878015742001741659224169432000625)
def q11EdgeS002G018082F03LogP3 : Rat := ((701559665023886563166714535374271905575663990722863085216462016009 : Rat) / 145462253253353530253047542747177394572503019207334980346110698564132015625)
def q11EdgeS002G018082F03LogP4 : Rat := ((6233799303101191434386484754629023484365467762683185532830628589382992627348359810417121 : Rat) / 765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625)
def q11EdgeS002G018082F03LogP5 : Rat := ((55391231407269963057831241566582810391988865836015746361518404379361933771301878191372459148690354519585593849 : Rat) / 4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625)
def q11EdgeS002G018082F03LogP6 : Rat := ((492185963588427923507053745075527138921409208176575524716422176486243739602953270953463730055025969897031658222026059904680572288081 : Rat) / 21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625)
theorem q11EdgeS002G018082F03LogH6_exact : hsum (q11EdgeS002G018082F03LogY ^ 2) 6 0 = q11EdgeS002G018082F03LogH6 := by
  have hBridge1 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt2 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge6 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge8 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082F03LogH5_exact : hsum (q11EdgeS002G018082F03LogY ^ 2) 5 1 = q11EdgeS002G018082F03LogH5 := by
  have hBridge1 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt2 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge6 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge8 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8885629567784436812569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5259164681713588047891225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH6)) = q11EdgeS002G018082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 5 0 q11EdgeS002G018082F03LogH6 q11EdgeS002G018082F03LogH5 q11EdgeS002G018082F03LogH6_exact hBridge32
theorem q11EdgeS002G018082F03LogH4_exact : hsum (q11EdgeS002G018082F03LogY ^ 2) 4 2 = q11EdgeS002G018082F03LogH4 := by
  have hBridge1 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt2 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge6 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge8 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F03LogH4 = N3.frac (2145584524628130683633948) (19283603832949822842267825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57850811498849468526803475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8885629567784436812569 : Int) * (1 : Int) * (57850811498849468526803475 : Int) = (8885629567784436812569 : Int) * 5259164681713588047891225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH5) = N3.frac (8885629567784436812569) (57850811498849468526803475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57850811498849468526803475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19283603832949822842267825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57850811498849468526803475 + (8885629567784436812569 : Int) * 9) * (19283603832949822842267825 : Int) = (2145584524628130683633948 : Int) * 9 * 57850811498849468526803475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH5)) = N3.frac (2145584524628130683633948) (19283603832949822842267825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19283603832949822842267825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19283603832949822842267825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2145584524628130683633948 : Int) * 19283603832949822842267825 = (2145584524628130683633948 : Int) * 19283603832949822842267825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH5)) = q11EdgeS002G018082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 4 1 q11EdgeS002G018082F03LogH5 q11EdgeS002G018082F03LogH4 q11EdgeS002G018082F03LogH5_exact hBridge32
theorem q11EdgeS002G018082F03LogH3_exact : hsum (q11EdgeS002G018082F03LogY ^ 2) 3 3 = q11EdgeS002G018082F03LogH3 := by
  have hBridge1 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt2 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge6 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge8 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F03LogH3 = N3.frac (101549102299451996584900628106590118975009487782509) (709909537500845370869070711378035920087015421349375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F03LogH4 = N3.frac (2145584524628130683633948) (19283603832949822842267825) := rfl
  have hInt19 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19283603832949822842267825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101415648214406481552724387339719417155287917335625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8885629567784436812569 : Int) * (2145584524628130683633948 : Int) * (101415648214406481552724387339719417155287917335625 : Int) = (19064869292216433168034395267243117103081492412 : Int) * 5259164681713588047891225 * 19283603832949822842267825 := rfl
  have hBridge23 : ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH4) = N3.frac (19064869292216433168034395267243117103081492412) (101415648214406481552724387339719417155287917335625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101415648214406481552724387339719417155287917335625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (709909537500845370869070711378035920087015421349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101415648214406481552724387339719417155287917335625 + (19064869292216433168034395267243117103081492412 : Int) * 7) * (709909537500845370869070711378035920087015421349375 : Int) = (101549102299451996584900628106590118975009487782509 : Int) * 7 * 101415648214406481552724387339719417155287917335625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH4)) = N3.frac (101549102299451996584900628106590118975009487782509) (709909537500845370869070711378035920087015421349375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (709909537500845370869070711378035920087015421349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (709909537500845370869070711378035920087015421349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101549102299451996584900628106590118975009487782509 : Int) * 709909537500845370869070711378035920087015421349375 = (101549102299451996584900628106590118975009487782509 : Int) * 709909537500845370869070711378035920087015421349375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH4)) = q11EdgeS002G018082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 3 2 q11EdgeS002G018082F03LogH4 q11EdgeS002G018082F03LogH3 q11EdgeS002G018082F03LogH4_exact hBridge32
theorem q11EdgeS002G018082F03LogH2_exact : hsum (q11EdgeS002G018082F03LogY ^ 2) 2 4 = q11EdgeS002G018082F03LogH2 := by
  have hBridge1 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt2 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge6 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge8 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F03LogH2 = N3.frac (106801223010455537976455674416446842340428870987082494277215404810059128928) (533361595262296277594507656739650446765844403760228261269072561401817390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F03LogH3 = N3.frac (101549102299451996584900628106590118975009487782509) (709909537500845370869070711378035920087015421349375) := rfl
  have hInt19 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (709909537500845370869070711378035920087015421349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (533361595262296277594507656739650446765844403760228261269072561401817390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8885629567784436812569 : Int) * (101549102299451996584900628106590118975009487782509 : Int) * (533361595262296277594507656739650446765844403760228261269072561401817390625 : Int) = (128903957996282457554143068516752987259990235036842023400892529695650803 : Int) * 5259164681713588047891225 * 709909537500845370869070711378035920087015421349375 := rfl
  have hBridge23 : ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH3) = N3.frac (128903957996282457554143068516752987259990235036842023400892529695650803) (533361595262296277594507656739650446765844403760228261269072561401817390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (533361595262296277594507656739650446765844403760228261269072561401817390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (533361595262296277594507656739650446765844403760228261269072561401817390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 533361595262296277594507656739650446765844403760228261269072561401817390625 + (128903957996282457554143068516752987259990235036842023400892529695650803 : Int) * 5) * (533361595262296277594507656739650446765844403760228261269072561401817390625 : Int) = (106801223010455537976455674416446842340428870987082494277215404810059128928 : Int) * 5 * 533361595262296277594507656739650446765844403760228261269072561401817390625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH3)) = N3.frac (106801223010455537976455674416446842340428870987082494277215404810059128928) (533361595262296277594507656739650446765844403760228261269072561401817390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (533361595262296277594507656739650446765844403760228261269072561401817390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (533361595262296277594507656739650446765844403760228261269072561401817390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106801223010455537976455674416446842340428870987082494277215404810059128928 : Int) * 533361595262296277594507656739650446765844403760228261269072561401817390625 = (106801223010455537976455674416446842340428870987082494277215404810059128928 : Int) * 533361595262296277594507656739650446765844403760228261269072561401817390625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH3)) = q11EdgeS002G018082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 2 3 q11EdgeS002G018082F03LogH3 q11EdgeS002G018082F03LogH2 q11EdgeS002G018082F03LogH3_exact hBridge32
theorem q11EdgeS002G018082F03LogH1_exact : hsum (q11EdgeS002G018082F03LogY ^ 2) 1 5 = q11EdgeS002G018082F03LogH1 := by
  have hBridge1 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt2 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge6 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge8 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F03LogH1 = N3.frac (935961150900352567844731928274869256759910453570755002237904994649676456693357850690495555386817907) (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F03LogH2 = N3.frac (106801223010455537976455674416446842340428870987082494277215404810059128928) (533361595262296277594507656739650446765844403760228261269072561401817390625) := rfl
  have hInt19 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (533361595262296277594507656739650446765844403760228261269072561401817390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8885629567784436812569 : Int) * (106801223010455537976455674416446842340428870987082494277215404810059128928 : Int) * (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 : Int) = (948996105057243289339278571230650554791053055619199581779303807991612450651129628140700941896032 : Int) * 5259164681713588047891225 * 533361595262296277594507656739650446765844403760228261269072561401817390625 := rfl
  have hBridge23 : ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH2) = N3.frac (948996105057243289339278571230650554791053055619199581779303807991612450651129628140700941896032) (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 + (948996105057243289339278571230650554791053055619199581779303807991612450651129628140700941896032 : Int) * 3) * (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 : Int) = (935961150900352567844731928274869256759910453570755002237904994649676456693357850690495555386817907 : Int) * 3 * 2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH2)) = N3.frac (935961150900352567844731928274869256759910453570755002237904994649676456693357850690495555386817907) (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (935961150900352567844731928274869256759910453570755002237904994649676456693357850690495555386817907 : Int) * 2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 = (935961150900352567844731928274869256759910453570755002237904994649676456693357850690495555386817907 : Int) * 2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH2)) = q11EdgeS002G018082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 1 4 q11EdgeS002G018082F03LogH2 q11EdgeS002G018082F03LogH1 q11EdgeS002G018082F03LogH2_exact hBridge32
theorem q11EdgeS002G018082F03LogH0_exact : hsum (q11EdgeS002G018082F03LogY ^ 2) 0 6 = q11EdgeS002G018082F03LogH0 := by
  have hBridge1 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt2 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge6 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge8 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F03LogH0 = N3.frac (14760465308493744086312753412390522941774096804328000547021838117864800892818449549565547620988141084527940403110317561013708) (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F03LogH1 = N3.frac (935961150900352567844731928274869256759910453570755002237904994649676456693357850690495555386817907) (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625) := rfl
  have hInt19 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8885629567784436812569 : Int) * (935961150900352567844731928274869256759910453570755002237904994649676456693357850690495555386817907 : Int) * (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 : Int) = (8316604076737723829466208879926537406839378513198635587099185907066456586413532769082698270656540265694953105806691873083 : Int) * 5259164681713588047891225 * 2805036464385885973666177949110915818615358201545407407968377072525054532728120163187064563334765625 := rfl
  have hBridge23 : ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH1) = N3.frac (8316604076737723829466208879926537406839378513198635587099185907066456586413532769082698270656540265694953105806691873083) (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 + (8316604076737723829466208879926537406839378513198635587099185907066456586413532769082698270656540265694953105806691873083 : Int) * 1) * (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 : Int) = (14760465308493744086312753412390522941774096804328000547021838117864800892818449549565547620988141084527940403110317561013708 : Int) * 1 * 14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH1)) = N3.frac (14760465308493744086312753412390522941774096804328000547021838117864800892818449549565547620988141084527940403110317561013708) (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14760465308493744086312753412390522941774096804328000547021838117864800892818449549565547620988141084527940403110317561013708 : Int) * 14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 = (14760465308493744086312753412390522941774096804328000547021838117864800892818449549565547620988141084527940403110317561013708 : Int) * 14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082F03LogY ^ 2) * q11EdgeS002G018082F03LogH1)) = q11EdgeS002G018082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 0 5 q11EdgeS002G018082F03LogH1 q11EdgeS002G018082F03LogH0 q11EdgeS002G018082F03LogH1_exact hBridge32
theorem q11EdgeS002G018082F03LogP0_exact : (q11EdgeS002G018082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082F03LogP0 := by
  have hBridge1 : q11EdgeS002G018082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082F03LogP1_exact : (q11EdgeS002G018082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082F03LogP1 := by
  have hBridge1 : q11EdgeS002G018082F03LogP1 = N3.frac (8885629567784436812569) (5259164681713588047891225) := rfl
  have hBridge2 : q11EdgeS002G018082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt4 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge8 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge10 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8885629567784436812569 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 1 * 5259164681713588047891225 := rfl
  have hBridge15 : (q11EdgeS002G018082F03LogP0 * (q11EdgeS002G018082F03LogY ^ 2)) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8885629567784436812569 : Int) * 5259164681713588047891225 = (8885629567784436812569 : Int) * 5259164681713588047891225 := rfl
  have hBridge19 : (q11EdgeS002G018082F03LogP0 * (q11EdgeS002G018082F03LogY ^ 2)) = q11EdgeS002G018082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 0 q11EdgeS002G018082F03LogP0 q11EdgeS002G018082F03LogP1 q11EdgeS002G018082F03LogP0_exact hBridge19
theorem q11EdgeS002G018082F03LogP2_exact : (q11EdgeS002G018082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082F03LogP2 := by
  have hBridge1 : q11EdgeS002G018082F03LogP2 = N3.frac (78954412815885037360028028368159412436379761) (27658813149383585878015742001741659224169432000625) := rfl
  have hBridge2 : q11EdgeS002G018082F03LogP1 = N3.frac (8885629567784436812569) (5259164681713588047891225) := rfl
  have hBridge3 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt4 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge8 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge10 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge9.trans hBridge8
  have hInt11 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27658813149383585878015742001741659224169432000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8885629567784436812569 : Int) * (8885629567784436812569 : Int) * (27658813149383585878015742001741659224169432000625 : Int) = (78954412815885037360028028368159412436379761 : Int) * 5259164681713588047891225 * 5259164681713588047891225 := rfl
  have hBridge15 : (q11EdgeS002G018082F03LogP1 * (q11EdgeS002G018082F03LogY ^ 2)) = N3.frac (78954412815885037360028028368159412436379761) (27658813149383585878015742001741659224169432000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27658813149383585878015742001741659224169432000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27658813149383585878015742001741659224169432000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78954412815885037360028028368159412436379761 : Int) * 27658813149383585878015742001741659224169432000625 = (78954412815885037360028028368159412436379761 : Int) * 27658813149383585878015742001741659224169432000625 := rfl
  have hBridge19 : (q11EdgeS002G018082F03LogP1 * (q11EdgeS002G018082F03LogY ^ 2)) = q11EdgeS002G018082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 1 q11EdgeS002G018082F03LogP1 q11EdgeS002G018082F03LogP2 q11EdgeS002G018082F03LogP1_exact hBridge19
theorem q11EdgeS002G018082F03LogP3_exact : (q11EdgeS002G018082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082F03LogP3 := by
  have hBridge1 : q11EdgeS002G018082F03LogP3 = N3.frac (701559665023886563166714535374271905575663990722863085216462016009) (145462253253353530253047542747177394572503019207334980346110698564132015625) := rfl
  have hBridge2 : q11EdgeS002G018082F03LogP2 = N3.frac (78954412815885037360028028368159412436379761) (27658813149383585878015742001741659224169432000625) := rfl
  have hBridge3 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt4 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge8 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge10 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge9.trans hBridge8
  have hInt11 : (27658813149383585878015742001741659224169432000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145462253253353530253047542747177394572503019207334980346110698564132015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78954412815885037360028028368159412436379761 : Int) * (8885629567784436812569 : Int) * (145462253253353530253047542747177394572503019207334980346110698564132015625 : Int) = (701559665023886563166714535374271905575663990722863085216462016009 : Int) * 27658813149383585878015742001741659224169432000625 * 5259164681713588047891225 := rfl
  have hBridge15 : (q11EdgeS002G018082F03LogP2 * (q11EdgeS002G018082F03LogY ^ 2)) = N3.frac (701559665023886563166714535374271905575663990722863085216462016009) (145462253253353530253047542747177394572503019207334980346110698564132015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145462253253353530253047542747177394572503019207334980346110698564132015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145462253253353530253047542747177394572503019207334980346110698564132015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (701559665023886563166714535374271905575663990722863085216462016009 : Int) * 145462253253353530253047542747177394572503019207334980346110698564132015625 = (701559665023886563166714535374271905575663990722863085216462016009 : Int) * 145462253253353530253047542747177394572503019207334980346110698564132015625 := rfl
  have hBridge19 : (q11EdgeS002G018082F03LogP2 * (q11EdgeS002G018082F03LogY ^ 2)) = q11EdgeS002G018082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 2 q11EdgeS002G018082F03LogP2 q11EdgeS002G018082F03LogP3 q11EdgeS002G018082F03LogP2_exact hBridge19
theorem q11EdgeS002G018082F03LogP4_exact : (q11EdgeS002G018082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082F03LogP4 := by
  have hBridge1 : q11EdgeS002G018082F03LogP4 = N3.frac (6233799303101191434386484754629023484365467762683185532830628589382992627348359810417121) (765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625) := rfl
  have hBridge2 : q11EdgeS002G018082F03LogP3 = N3.frac (701559665023886563166714535374271905575663990722863085216462016009) (145462253253353530253047542747177394572503019207334980346110698564132015625) := rfl
  have hBridge3 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt4 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge8 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge10 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge9.trans hBridge8
  have hInt11 : (145462253253353530253047542747177394572503019207334980346110698564132015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (701559665023886563166714535374271905575663990722863085216462016009 : Int) * (8885629567784436812569 : Int) * (765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625 : Int) = (6233799303101191434386484754629023484365467762683185532830628589382992627348359810417121 : Int) * 145462253253353530253047542747177394572503019207334980346110698564132015625 * 5259164681713588047891225 := rfl
  have hBridge15 : (q11EdgeS002G018082F03LogP3 * (q11EdgeS002G018082F03LogY ^ 2)) = N3.frac (6233799303101191434386484754629023484365467762683185532830628589382992627348359810417121) (765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6233799303101191434386484754629023484365467762683185532830628589382992627348359810417121 : Int) * 765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625 = (6233799303101191434386484754629023484365467762683185532830628589382992627348359810417121 : Int) * 765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625 := rfl
  have hBridge19 : (q11EdgeS002G018082F03LogP3 * (q11EdgeS002G018082F03LogY ^ 2)) = q11EdgeS002G018082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 3 q11EdgeS002G018082F03LogP3 q11EdgeS002G018082F03LogP4 q11EdgeS002G018082F03LogP3_exact hBridge19
theorem q11EdgeS002G018082F03LogP5_exact : (q11EdgeS002G018082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082F03LogP5 := by
  have hBridge1 : q11EdgeS002G018082F03LogP5 = N3.frac (55391231407269963057831241566582810391988865836015746361518404379361933771301878191372459148690354519585593849) (4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625) := rfl
  have hBridge2 : q11EdgeS002G018082F03LogP4 = N3.frac (6233799303101191434386484754629023484365467762683185532830628589382992627348359810417121) (765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625) := rfl
  have hBridge3 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt4 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge8 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge10 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge9.trans hBridge8
  have hInt11 : (765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6233799303101191434386484754629023484365467762683185532830628589382992627348359810417121 : Int) * (8885629567784436812569 : Int) * (4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625 : Int) = (55391231407269963057831241566582810391988865836015746361518404379361933771301878191372459148690354519585593849 : Int) * 765009944832514356454412167939340677804188600421474747627739201597742145289487317232835790000390625 * 5259164681713588047891225 := rfl
  have hBridge15 : (q11EdgeS002G018082F03LogP4 * (q11EdgeS002G018082F03LogY ^ 2)) = N3.frac (55391231407269963057831241566582810391988865836015746361518404379361933771301878191372459148690354519585593849) (4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55391231407269963057831241566582810391988865836015746361518404379361933771301878191372459148690354519585593849 : Int) * 4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625 = (55391231407269963057831241566582810391988865836015746361518404379361933771301878191372459148690354519585593849 : Int) * 4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625 := rfl
  have hBridge19 : (q11EdgeS002G018082F03LogP4 * (q11EdgeS002G018082F03LogY ^ 2)) = q11EdgeS002G018082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 4 q11EdgeS002G018082F03LogP4 q11EdgeS002G018082F03LogP5 q11EdgeS002G018082F03LogP4_exact hBridge19
theorem q11EdgeS002G018082F03LogP6_exact : (q11EdgeS002G018082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082F03LogP6 := by
  have hBridge1 : q11EdgeS002G018082F03LogP6 = N3.frac (492185963588427923507053745075527138921409208176575524716422176486243739602953270953463730055025969897031658222026059904680572288081) (21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625) := rfl
  have hBridge2 : q11EdgeS002G018082F03LogP5 = N3.frac (55391231407269963057831241566582810391988865836015746361518404379361933771301878191372459148690354519585593849) (4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625) := rfl
  have hBridge3 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hInt4 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge8 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge10 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge9.trans hBridge8
  have hInt11 : (4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55391231407269963057831241566582810391988865836015746361518404379361933771301878191372459148690354519585593849 : Int) * (8885629567784436812569 : Int) * (21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625 : Int) = (492185963588427923507053745075527138921409208176575524716422176486243739602953270953463730055025969897031658222026059904680572288081 : Int) * 4023313283022819917040896510048344473918342934313127794027656072352109391699646186399035888013859421162430577273957509765625 * 5259164681713588047891225 := rfl
  have hBridge15 : (q11EdgeS002G018082F03LogP5 * (q11EdgeS002G018082F03LogY ^ 2)) = N3.frac (492185963588427923507053745075527138921409208176575524716422176486243739602953270953463730055025969897031658222026059904680572288081) (21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (492185963588427923507053745075527138921409208176575524716422176486243739602953270953463730055025969897031658222026059904680572288081 : Int) * 21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625 = (492185963588427923507053745075527138921409208176575524716422176486243739602953270953463730055025969897031658222026059904680572288081 : Int) * 21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625 := rfl
  have hBridge19 : (q11EdgeS002G018082F03LogP5 * (q11EdgeS002G018082F03LogY ^ 2)) = q11EdgeS002G018082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03LogY ^ 2) 5 q11EdgeS002G018082F03LogP5 q11EdgeS002G018082F03LogP6 q11EdgeS002G018082F03LogP5_exact hBridge19
def q11EdgeS002G018082F03LogPositive : QI := ⟨((3901056872355 : Rat) / 1099511627776), ((3901056872357 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G018082F03LogPositive_exact : logPos q11EdgeS002G018082F03LogArgument q11EdgeS002G018082F03LogK = q11EdgeS002G018082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082F03LogArgument q11EdgeS002G018082F03LogK q11EdgeS002G018082F03LogDown q11EdgeS002G018082F03LogUp q11EdgeS002G018082F03LogY q11EdgeS002G018082F03LogH0 q11EdgeS002G018082F03LogP6 q11EdgeS002G018082F03LogPositive
    q11EdgeS002G018082F03LogDown_exact q11EdgeS002G018082F03LogUp_exact q11EdgeS002G018082F03LogY_exact q11EdgeS002G018082F03LogH0_exact q11EdgeS002G018082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F03LogDown = N3.frac (1193775245189) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082F03LogUp = N3.frac (596887622595) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G018082F03LogY = N3.frac (94263617413) (2293286872965) := rfl
  have hBridge7 : q11EdgeS002G018082F03LogH0 = N3.frac (14760465308493744086312753412390522941774096804328000547021838117864800892818449549565547620988141084527940403110317561013708) (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625) := rfl
  have hBridge8 : q11EdgeS002G018082F03LogP6 = N3.frac (492185963588427923507053745075527138921409208176575524716422176486243739602953270953463730055025969897031658222026059904680572288081) (21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1193775245189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193775245188 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2293286872965 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2293286872964 rfl
  have hInt15 : (0 : Int) * 2293286872965 ≤ (94263617413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94263617413 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G018082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94263617413 : Int) * (14760465308493744086312753412390522941774096804328000547021838117864800892818449549565547620988141084527940403110317561013708 : Int) * (33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125 : Int) = (1391374854677713311856116637528190468330392736636800566127721264898427591820059147608088961310658460202008667867655969804331455360497404 : Int) * 2293286872965 * 14752148704417006362483287203510596404367257425814801911434738931957734436232036016796464922717484544262245450004510869140625 := rfl
  have hBridge21 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0) = N3.frac (1391374854677713311856116637528190468330392736636800566127721264898427591820059147608088961310658460202008667867655969804331455360497404) (33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1391374854677713311856116637528190468330392736636800566127721264898427591820059147608088961310658460202008667867655969804331455360497404 : Int) * (33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125 : Int) = (2782749709355426623712233275056380936660785473273601132255442529796855183640118295216177922621316920404017335735311939608662910720994808 : Int) * 1 * 33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0)) = N3.frac (2782749709355426623712233275056380936660785473273601132255442529796855183640118295216177922621316920404017335735311939608662910720994808) (33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48524269531393931970720930847307561731505231759331815420829199703090037385476434713179340257742070293470127582556983886725664578505752610146331988256094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94263617413 : Int) * (492185963588427923507053745075527138921409208176575524716422176486243739602953270953463730055025969897031658222026059904680572288081 : Int) * (48524269531393931970720930847307561731505231759331815420829199703090037385476434713179340257742070293470127582556983886725664578505752610146331988256094970703125 : Int) = (46395229367748318375594943432628323012586219074371986610368545362488044527399183658074230777078877464153047234990040320570628714137557403954453 : Int) * 2293286872965 * 21159267121542759696411922659918342900052161839079973264730320883564224987564904003941469340054963860760760268688639764489580702476243553125244140625 := rfl
  have hBridge31 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) = N3.frac (46395229367748318375594943432628323012586219074371986610368545362488044527399183658074230777078877464153047234990040320570628714137557403954453) (48524269531393931970720930847307561731505231759331815420829199703090037385476434713179340257742070293470127582556983886725664578505752610146331988256094970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2293286872965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94263617413 : Int) * (94263617413 : Int) * (5259164681713588047891225 : Int) = (8885629567784436812569 : Int) * 2293286872965 * 2293286872965 := rfl
  have hBridge36 : (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) = N3.frac (8885629567784436812569) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G018082F03LogY ^ 2) = (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogY) := pow_two q11EdgeS002G018082F03LogY
  have hBridge38 : (q11EdgeS002G018082F03LogY ^ 2) = N3.frac (8885629567784436812569) (5259164681713588047891225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5259164681713588047891225 - (8885629567784436812569 : Int) * 1) * (5259164681713588047891225 : Int) = (5250279052145803611078656 : Int) * 1 * 5259164681713588047891225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2)) = N3.frac (5250279052145803611078656) (5259164681713588047891225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48524269531393931970720930847307561731505231759331815420829199703090037385476434713179340257742070293470127582556983886725664578505752610146331988256094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5259164681713588047891225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48442285279103355638145157656035937921059145393265765724783233356073289143801131318532115579595172122984073056427896238414027530542490968073993348710400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5250279052145803611078656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (46395229367748318375594943432628323012586219074371986610368545362488044527399183658074230777078877464153047234990040320570628714137557403954453 : Int) * 5259164681713588047891225 * (48442285279103355638145157656035937921059145393265765724783233356073289143801131318532115579595172122984073056427896238414027530542490968073993348710400000000000 : Int) = (46395229367748318375594943432628323012586219074371986610368545362488044527399183658074230777078877464153047234990040320570628714137557403954453 : Int) * 48524269531393931970720930847307561731505231759331815420829199703090037385476434713179340257742070293470127582556983886725664578505752610146331988256094970703125 * (5250279052145803611078656 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2))) = N3.frac (46395229367748318375594943432628323012586219074371986610368545362488044527399183658074230777078877464153047234990040320570628714137557403954453) (48442285279103355638145157656035937921059145393265765724783233356073289143801131318532115579595172122984073056427896238414027530542490968073993348710400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48442285279103355638145157656035937921059145393265765724783233356073289143801131318532115579595172122984073056427896238414027530542490968073993348710400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24221142639551677819072578828017968960529572696632882862391616678036644571900565659266057789797586061492036528213948119207013765271245484036996674355200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (46395229367748318375594943432628323012586219074371986610368545362488044527399183658074230777078877464153047234990040320570628714137557403954453 : Int) * (24221142639551677819072578828017968960529572696632882862391616678036644571900565659266057789797586061492036528213948119207013765271245484036996674355200000000000 : Int) = (46395229367748318375594943432628323012586219074371986610368545362488044527399183658074230777078877464153047234990040320570628714137557403954453 : Int) * 1 * 48442285279103355638145157656035937921059145393265765724783233356073289143801131318532115579595172122984073056427896238414027530542490968073993348710400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2)))) = N3.frac (46395229367748318375594943432628323012586219074371986610368545362488044527399183658074230777078877464153047234990040320570628714137557403954453) (24221142639551677819072578828017968960529572696632882862391616678036644571900565659266057789797586061492036528213948119207013765271245484036996674355200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G018082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G018082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G018082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G018082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((596887622595 : Int) * 1099511627776 - (1193775245189 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G018082F03LogUp - q11EdgeS002G018082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193775245189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1193775245189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1193775245189 : Int) = (1 : Int) * 1099511627776 * (1193775245189 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G018082F03LogUp - q11EdgeS002G018082F03LogDown) / q11EdgeS002G018082F03LogDown) = N3.frac (1) (1193775245189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24221142639551677819072578828017968960529572696632882862391616678036644571900565659266057789797586061492036528213948119207013765271245484036996674355200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (266432569035068456009798367108197658565825299662961711486307783458403090290906222251926635687773446676412401810353429311277151417983700324406963417907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2782749709355426623712233275056380936660785473273601132255442529796855183640118295216177922621316920404017335735311939608662910720994808 : Int) * 24221142639551677819072578828017968960529572696632882862391616678036644571900565659266057789797586061492036528213948119207013765271245484036996674355200000000000 - (46395229367748318375594943432628323012586219074371986610368545362488044527399183658074230777078877464153047234990040320570628714137557403954453 : Int) * 33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125) * (266432569035068456009798367108197658565825299662961711486307783458403090290906222251926635687773446676412401810353429311277151417983700324406963417907200000000000 : Int) = (21915318759590429161679766683000067703817442425839196950058375990045129864020051305658434556425465362006792268694298249357917664790164872067953138123351939928089 : Int) * 33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125 * 24221142639551677819072578828017968960529572696632882862391616678036644571900565659266057789797586061492036528213948119207013765271245484036996674355200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2))))) = N3.frac (21915318759590429161679766683000067703817442425839196950058375990045129864020051305658434556425465362006792268694298249357917664790164872067953138123351939928089) (266432569035068456009798367108197658565825299662961711486307783458403090290906222251926635687773446676412401810353429311277151417983700324406963417907200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G018082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (266432569035068456009798367108197658565825299662961711486307783458403090290906222251926635687773446676412401810353429311277151417983700324406963417907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21915318759590429161679766683000067703817442425839196950058375990045129864020051305658434556425465362006792268694298249357917664790164872067953138123351939928089 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 266432569035068456009798367108197658565825299662961711486307783458403090290906222251926635687773446676412401810353429311277151417983700324406963417907200000000000) * (520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000 : Int) = (1846289529178894282515521128812841555785637038691803398793587551436291699987714751964437081692756334566514887584302017456124659830044510726822322944559257595225242017501 : Int) * 266432569035068456009798367108197658565825299662961711486307783458403090290906222251926635687773446676412401810353429311277151417983700324406963417907200000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2))))) + ((q11EdgeS002G018082F03LogK : Rat) * L2.lo)) = N3.frac (1846289529178894282515521128812841555785637038691803398793587551436291699987714751964437081692756334566514887584302017456124659830044510726822322944559257595225242017501) (520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24221142639551677819072578828017968960529572696632882862391616678036644571900565659266057789797586061492036528213948119207013765271245484036996674355200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2782749709355426623712233275056380936660785473273601132255442529796855183640118295216177922621316920404017335735311939608662910720994808 : Int) * 24221142639551677819072578828017968960529572696632882862391616678036644571900565659266057789797586061492036528213948119207013765271245484036996674355200000000000 + (46395229367748318375594943432628323012586219074371986610368545362488044527399183658074230777078877464153047234990040320570628714137557403954453 : Int) * 33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125) * (53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000 : Int) = (4383063751918086036474962554692614393381239588732460645391039125245767058425609856079082831841501167927973872885920492144991366914210384924356969829922965385211 : Int) * 33830908971867152604385807003012815198413560451480002542685077321940496710812463074114419259485090520641883000950143976235858223095703125 * 24221142639551677819072578828017968960529572696632882862391616678036644571900565659266057789797586061492036528213948119207013765271245484036996674355200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2))))) = N3.frac (4383063751918086036474962554692614393381239588732460645391039125245767058425609856079082831841501167927973872885920492144991366914210384924356969829922965385211) (53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193775245189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4383063751918086036474962554692614393381239588732460645391039125245767058425609856079082831841501167927973872885920492144991366914210384924356969829922965385211 : Int) * 1193775245189 + (1 : Int) * 53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000) * (53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000 : Int) = (4383063751962723009826321757352703717078752389422455804908845391322591404371199318084106094098406093587577124573064889073075090783729564367768543630882965385211 : Int) * 53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000 * 1193775245189 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2))))) + ((q11EdgeS002G018082F03LogUp - q11EdgeS002G018082F03LogDown) / q11EdgeS002G018082F03LogDown)) = N3.frac (4383063751962723009826321757352703717078752389422455804908845391322591404371199318084106094098406093587577124573064889073075090783729564367768543630882965385211) (53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G018082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4383063751962723009826321757352703717078752389422455804908845391322591404371199318084106094098406093587577124573064889073075090783729564367768543630882965385211 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000) * (520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000 : Int) = (1846289529179330192454552388478737636179436474935580879979749616797390597869096557046574017953539725615715525343305715560401065685865311696211532587373674369873681113379 : Int) * 53286513807013691201959673421639531713165059932592342297261556691680618058181244450385327137554689335282480362070685862255430283596740064881392683581440000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2))))) + ((q11EdgeS002G018082F03LogUp - q11EdgeS002G018082F03LogDown) / q11EdgeS002G018082F03LogDown)) + ((q11EdgeS002G018082F03LogK : Rat) * L2.hi)) = N3.frac (1846289529179330192454552388478737636179436474935580879979749616797390597869096557046574017953539725615715525343305715560401065685865311696211532587373674369873681113379) (520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901056872355 : Int) * 520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000 ≤ (1846289529178894282515521128812841555785637038691803398793587551436291699987714751964437081692756334566514887584302017456124659830044510726822322944559257595225242017501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122710423040484307780612582879945635242513739292426152029079726546395359963211134711422932630184003593233938376137403761895890600991920088788597128197176026074789707776 rfl
  have hInt114 : (1846289529178894282515521128812841555785637038691803398793587551436291699987714751964437081692756334566514887584302017456124659830044510726822322944559257595225242017501 : Int) * 1099511627776 < ((3901056872355 : Int)+1) * 520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397665688356133770363524852878252916643863799111795940717615163020798175761215080624371277697498509446634033909709137861692295762257494607318753297402823973925210292223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2))))) + ((q11EdgeS002G018082F03LogK : Rat) * L2.lo))) = N3.frac (3901056872355) 1099511627776 := root129_rdn_cert (3901056872355 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901056872357 : Int)-1) * 520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000 < (1846289529179330192454552388478737636179436474935580879979749616797390597869096557046574017953539725615715525343305715560401065685865311696211532587373674369873681113379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81622358271863461433608414566324325023045691018471830606339274656908094248317088003133847754243216572850868726927251302654942650991148253676176476382216472492301615103 rfl
  have hInt118 : (1846289529179330192454552388478737636179436474935580879979749616797390597869096557046574017953539725615715525343305715560401065685865311696211532587373674369873681113379 : Int) * 1099511627776 ≤ (3901056872357 : Int) * 520376111396618078144137435758198551886377538404222092746694889567193535724426215335794210327682513039867972285846541623588186363249414696107350425600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438753753124754616710529021191874226863331847385750262140355614910285441476109127332660362573439296467017103558919290320933243712258266442431173949217783527507698384896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2))))) + ((q11EdgeS002G018082F03LogUp - q11EdgeS002G018082F03LogDown) / q11EdgeS002G018082F03LogDown)) + ((q11EdgeS002G018082F03LogK : Rat) * L2.hi))) = N3.frac (3901056872357) 1099511627776 := root129_rup_cert (3901056872357 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G018082F03LogPositive.lo = N3.frac (3901056872355) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G018082F03LogPositive.hi = N3.frac (3901056872357) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901056872355 : Int) * 1099511627776 = (3901056872355 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2))))) + ((q11EdgeS002G018082F03LogK : Rat) * L2.lo))) = q11EdgeS002G018082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901056872357 : Int) * 1099511627776 = (3901056872357 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082F03LogY * q11EdgeS002G018082F03LogP6) / ((1 : Rat) - (q11EdgeS002G018082F03LogY ^ 2))))) + ((q11EdgeS002G018082F03LogUp - q11EdgeS002G018082F03LogDown) / q11EdgeS002G018082F03LogDown)) + ((q11EdgeS002G018082F03LogK : Rat) * L2.hi))) = q11EdgeS002G018082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G018082F03LogValue : QI := ⟨((3901056872355 : Rat) / 1099511627776), ((3901056872357 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G018082F03LogValue_exact : logI q11EdgeS002G018082F03LogArgument = q11EdgeS002G018082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082F03LogArgument q11EdgeS002G018082F03LogK q11EdgeS002G018082F03LogPositive q11EdgeS002G018082F03LogValue q11EdgeS002G018082F03LogK_exact q11EdgeS002G018082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F03LogArgument = N3.frac (214493950940423109061504254170138105260041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (214493950940423109061504254170138105260041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214493950940423109061504254170138105260040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082F03LogPositive.lo = N3.frac (3901056872355) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G018082F03LogPositive.hi = N3.frac (3901056872357) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G018082F03LogValue.lo = N3.frac (3901056872355) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G018082F03LogValue.hi = N3.frac (3901056872357) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3901056872355 : Int) * 1099511627776 = (3901056872355 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G018082F03LogPositive.lo = q11EdgeS002G018082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3901056872357 : Int) * 1099511627776 = (3901056872357 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G018082F03LogPositive.hi = q11EdgeS002G018082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082F03AtanMagnitude : Rat := ((154312298195762244607 : Rat) / 4513960693750000000)
def q11EdgeS002G018082F03AtanReduced : Rat := ((4513960693750000000 : Rat) / 154312298195762244607)
def q11EdgeS002G018082F03AtanRatio : Rat := ((4513960693750000000 : Rat) / 154312298195762244607)
def q11EdgeS002G018082F03AtanDown : Rat := ((4020379717 : Rat) / 137438953472)
def q11EdgeS002G018082F03AtanUp : Rat := ((32163037737 : Rat) / 1099511627776)
def q11EdgeS002G018082F03AtanIndex : Nat := 0
theorem q11EdgeS002G018082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082F03AtanArgument = q11EdgeS002G018082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082F03AtanArgument = N3.frac (154312298195762244607) (4513960693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt5 : (0 : Int) * 4513960693750000000 ≤ (154312298195762244607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154312298195762244607 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082F03AtanMagnitude = N3.frac (154312298195762244607) (4513960693750000000) := rfl
  have hInt8 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (154312298195762244607 : Int) * 4513960693750000000 = (154312298195762244607 : Int) * 4513960693750000000 := rfl
  have hBridge11 : q11EdgeS002G018082F03AtanArgument = q11EdgeS002G018082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082F03AtanMagnitude = q11EdgeS002G018082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G018082F03AtanMagnitude = N3.frac (154312298195762244607) (4513960693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt5 : (1 : Int) * 4513960693750000000 < (154312298195762244607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149798337502012244606 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4513960693750000000 * (154312298195762244607 : Int) = (4513960693750000000 : Int) * 1 * (154312298195762244607 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082F03AtanMagnitude) = N3.frac (4513960693750000000) (154312298195762244607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082F03AtanReduced = N3.frac (4513960693750000000) (154312298195762244607) := rfl
  have hInt14 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4513960693750000000 : Int) * 154312298195762244607 = (4513960693750000000 : Int) * 154312298195762244607 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082F03AtanMagnitude) = q11EdgeS002G018082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082F03AtanIndex_exact : atIdx q11EdgeS002G018082F03AtanReduced = q11EdgeS002G018082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G018082F03AtanReduced = N3.frac (4513960693750000000) (154312298195762244607) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (154312298195762244607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154312298195762244606 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4513960693750000000 : Int) * 8 < (1 : Int) * 154312298195762244607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118200612645762244606 rfl
  have hBridge13 : q11EdgeS002G018082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082F03AtanIndex]
theorem q11EdgeS002G018082F03AtanRatio_exact : (q11EdgeS002G018082F03AtanReduced - (q11EdgeS002G018082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082F03AtanReduced * ((q11EdgeS002G018082F03AtanIndex : Rat) / 4)) = q11EdgeS002G018082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G018082F03AtanReduced = N3.frac (4513960693750000000) (154312298195762244607) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4513960693750000000 : Int) * 1 - (0 : Int) * 154312298195762244607) * (154312298195762244607 : Int) = (4513960693750000000 : Int) * 154312298195762244607 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082F03AtanReduced - ((q11EdgeS002G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4513960693750000000) (154312298195762244607) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4513960693750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 154312298195762244607 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082F03AtanReduced * ((q11EdgeS002G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082F03AtanReduced * ((q11EdgeS002G018082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4513960693750000000 : Int) * 1 * (154312298195762244607 : Int) = (4513960693750000000 : Int) * 154312298195762244607 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082F03AtanReduced - ((q11EdgeS002G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082F03AtanReduced * ((q11EdgeS002G018082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4513960693750000000) (154312298195762244607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082F03AtanRatio = N3.frac (4513960693750000000) (154312298195762244607) := rfl
  have hInt35 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (154312298195762244607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4513960693750000000 : Int) * 154312298195762244607 = (4513960693750000000 : Int) * 154312298195762244607 := rfl
  have hBridge38 : ((q11EdgeS002G018082F03AtanReduced - ((q11EdgeS002G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082F03AtanReduced * ((q11EdgeS002G018082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082F03AtanDown_exact : rdn q11EdgeS002G018082F03AtanRatio = q11EdgeS002G018082F03AtanDown := by
  have hBridge1 : q11EdgeS002G018082F03AtanRatio = N3.frac (4513960693750000000) (154312298195762244607) := rfl
  have hInt2 : 0 < (154312298195762244607 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32163037736 : Int) * 154312298195762244607 ≤ (4513960693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102758941020996510248 rfl
  have hInt4 : (4513960693750000000 : Int) * 1099511627776 < ((32163037736 : Int)+1) * 154312298195762244607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51553357174765734358 rfl
  have hBridge5 : (rdn q11EdgeS002G018082F03AtanRatio) = N3.frac (32163037736) 1099511627776 := root129_rdn_cert (32163037736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32163037736 : Int) * 137438953472 = (4020379717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082F03AtanRatio) = q11EdgeS002G018082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082F03AtanUp_exact : rup q11EdgeS002G018082F03AtanRatio = q11EdgeS002G018082F03AtanUp := by
  have hBridge1 : q11EdgeS002G018082F03AtanRatio = N3.frac (4513960693750000000) (154312298195762244607) := rfl
  have hInt2 : 0 < (154312298195762244607 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32163037737 : Int)-1) * 154312298195762244607 < (4513960693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102758941020996510247 rfl
  have hInt4 : (4513960693750000000 : Int) * 1099511627776 ≤ (32163037737 : Int) * 154312298195762244607 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51553357174765734359 rfl
  have hBridge5 : (rup q11EdgeS002G018082F03AtanRatio) = N3.frac (32163037737) 1099511627776 := root129_rup_cert (32163037737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082F03AtanUp = N3.frac (32163037737) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32163037737 : Int) * 1099511627776 = (32163037737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082F03AtanRatio) = q11EdgeS002G018082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082F03AtanH0 : Rat := ((8330629257945560082880636207431176866891185085923329766412776669709310031911871529070344992095306759471163450357277 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G018082F03AtanH1 : Rat := ((146973084224189072070422200552985052560725441364814735967143454345237812379384300098548304347 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G018082F03AtanH2 : Rat := ((4667957838908763188739581475041393574806384696222485095839649389445997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G018082F03AtanH3 : Rat := ((35300887290978946816669285673329285250665643215 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G018082F03AtanH4 : Rat := ((207638654168644604401823 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G018082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082F03AtanP1 : Rat := ((16163453068865000089 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G018082F03AtanP2 : Rat := ((261257215109401389309482871257970007921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G018082F03AtanP3 : Rat := ((4222818735323177355999347663417510676164791350438995704969 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G018082F03AtanP4 : Rat := ((68255332446720029588221200052966614716376640005874042971116167368760802742241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G018082F03AtanP5 : Rat := ((1103241862702337677425922146010658962536494878190170841245653458533803593645535094837137909059449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G018082F03AtanP6 : Rat := ((17832198071396439012388063525146605515918496198391918906758740272605713589914247451158915388012803665281229291290961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G018082F03AtanH6_exact : hsum (-q11EdgeS002G018082F03AtanDown ^ 2) 6 0 = q11EdgeS002G018082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge8 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (-16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082F03AtanH5_exact : hsum (-q11EdgeS002G018082F03AtanDown ^ 2) 5 1 = q11EdgeS002G018082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge8 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (-16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16163453068865000089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH6)) = q11EdgeS002G018082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F03AtanDown ^ 2) 5 0 q11EdgeS002G018082F03AtanH6 q11EdgeS002G018082F03AtanH5 q11EdgeS002G018082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e2321d2ee8598299 : q11EdgeS002G018082F03AtanH4 = N3.frac (207638654168644604401823) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanH4_exact : hsum (-q11EdgeS002G018082F03AtanDown ^ 2) 4 2 = q11EdgeS002G018082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge8 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (-16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F03AtanH4 = N3.frac (207638654168644604401823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e2321d2ee8598299
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16163453068865000089 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-16163453068865000089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH5) = N3.frac (-16163453068865000089) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-16163453068865000089 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207638654168644604401823 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH5)) = N3.frac (207638654168644604401823) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207638654168644604401823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207638654168644604401823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH5)) = q11EdgeS002G018082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F03AtanDown ^ 2) 4 1 q11EdgeS002G018082F03AtanH5 q11EdgeS002G018082F03AtanH4 q11EdgeS002G018082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_abdb67049500b0e1 : q11EdgeS002G018082F03AtanH3 = N3.frac (35300887290978946816669285673329285250665643215) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanH3_exact : hsum (-q11EdgeS002G018082F03AtanDown ^ 2) 3 3 = q11EdgeS002G018082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge8 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (-16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F03AtanH3 = N3.frac (35300887290978946816669285673329285250665643215) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_abdb67049500b0e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F03AtanH4 = N3.frac (207638654168644604401823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e2321d2ee8598299
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16163453068865000089 : Int) * (207638654168644604401823 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-3356157641937177074756010077959910686762247 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH4) = N3.frac (-3356157641937177074756010077959910686762247) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-3356157641937177074756010077959910686762247 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35300887290978946816669285673329285250665643215 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH4)) = N3.frac (35300887290978946816669285673329285250665643215) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35300887290978946816669285673329285250665643215 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35300887290978946816669285673329285250665643215 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH4)) = q11EdgeS002G018082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F03AtanDown ^ 2) 3 2 q11EdgeS002G018082F03AtanH4 q11EdgeS002G018082F03AtanH3 q11EdgeS002G018082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af458da17a86743c : q11EdgeS002G018082F03AtanH2 = N3.frac (4667957838908763188739581475041393574806384696222485095839649389445997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanH2_exact : hsum (-q11EdgeS002G018082F03AtanDown ^ 2) 2 4 = q11EdgeS002G018082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge8 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (-16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F03AtanH2 = N3.frac (4667957838908763188739581475041393574806384696222485095839649389445997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_af458da17a86743c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F03AtanH3 = N3.frac (35300887290978946816669285673329285250665643215) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_abdb67049500b0e1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16163453068865000089 : Int) * (35300887290978946816669285673329285250665643215 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-570584235017031137295777756951487880250114996533817302310217246135 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH3) = N3.frac (-570584235017031137295777756951487880250114996533817302310217246135) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-570584235017031137295777756951487880250114996533817302310217246135 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667957838908763188739581475041393574806384696222485095839649389445997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH3)) = N3.frac (4667957838908763188739581475041393574806384696222485095839649389445997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667957838908763188739581475041393574806384696222485095839649389445997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667957838908763188739581475041393574806384696222485095839649389445997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH3)) = q11EdgeS002G018082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F03AtanDown ^ 2) 2 3 q11EdgeS002G018082F03AtanH3 q11EdgeS002G018082F03AtanH2 q11EdgeS002G018082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74b66343cd1d4955 : q11EdgeS002G018082F03AtanH1 = N3.frac (146973084224189072070422200552985052560725441364814735967143454345237812379384300098548304347) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanH1_exact : hsum (-q11EdgeS002G018082F03AtanDown ^ 2) 1 5 = q11EdgeS002G018082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge8 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (-16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F03AtanH1 = N3.frac (146973084224189072070422200552985052560725441364814735967143454345237812379384300098548304347) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_74b66343cd1d4955
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F03AtanH2 = N3.frac (4667957838908763188739581475041393574806384696222485095839649389445997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_af458da17a86743c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16163453068865000089 : Int) * (4667957838908763188739581475041393574806384696222485095839649389445997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-75450317456642282081222579066933440177433302945037125652934342531587697281568379065693733 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH2) = N3.frac (-75450317456642282081222579066933440177433302945037125652934342531587697281568379065693733) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-75450317456642282081222579066933440177433302945037125652934342531587697281568379065693733 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146973084224189072070422200552985052560725441364814735967143454345237812379384300098548304347 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH2)) = N3.frac (146973084224189072070422200552985052560725441364814735967143454345237812379384300098548304347) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146973084224189072070422200552985052560725441364814735967143454345237812379384300098548304347 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146973084224189072070422200552985052560725441364814735967143454345237812379384300098548304347 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH2)) = q11EdgeS002G018082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F03AtanDown ^ 2) 1 4 q11EdgeS002G018082F03AtanH2 q11EdgeS002G018082F03AtanH1 q11EdgeS002G018082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c296855c88314d47 : q11EdgeS002G018082F03AtanH0 = N3.frac (8330629257945560082880636207431176866891185085923329766412776669709310031911871529070344992095306759471163450357277) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanH0_exact : hsum (-q11EdgeS002G018082F03AtanDown ^ 2) 0 6 = q11EdgeS002G018082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge8 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (-16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F03AtanH0 = N3.frac (8330629257945560082880636207431176866891185085923329766412776669709310031911871529070344992095306759471163450357277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c296855c88314d47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F03AtanH1 = N3.frac (146973084224189072070422200552985052560725441364814735967143454345237812379384300098548304347) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_74b66343cd1d4955
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16163453068865000089 : Int) * (146973084224189072070422200552985052560725441364814735967143454345237812379384300098548304347 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-2375592549244022987703266872877200162116706811214466036004863842412742638777565689813246013594161878626954086883 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH1) = N3.frac (-2375592549244022987703266872877200162116706811214466036004863842412742638777565689813246013594161878626954086883) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-2375592549244022987703266872877200162116706811214466036004863842412742638777565689813246013594161878626954086883 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8330629257945560082880636207431176866891185085923329766412776669709310031911871529070344992095306759471163450357277 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH1)) = N3.frac (8330629257945560082880636207431176866891185085923329766412776669709310031911871529070344992095306759471163450357277) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8330629257945560082880636207431176866891185085923329766412776669709310031911871529070344992095306759471163450357277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8330629257945560082880636207431176866891185085923329766412776669709310031911871529070344992095306759471163450357277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082F03AtanDown ^ 2)) * q11EdgeS002G018082F03AtanH1)) = q11EdgeS002G018082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F03AtanDown ^ 2) 0 5 q11EdgeS002G018082F03AtanH1 q11EdgeS002G018082F03AtanH0 q11EdgeS002G018082F03AtanH1_exact hBridge33
theorem q11EdgeS002G018082F03AtanP0_exact : (q11EdgeS002G018082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G018082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_81db426d5a8b2ef3 : q11EdgeS002G018082F03AtanP1 = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanP1_exact : (q11EdgeS002G018082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G018082F03AtanP1 = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_81db426d5a8b2ef3
  have hBridge2 : q11EdgeS002G018082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge10 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16163453068865000089 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F03AtanP0 * (q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16163453068865000089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (16163453068865000089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F03AtanP0 * (q11EdgeS002G018082F03AtanDown ^ 2)) = q11EdgeS002G018082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03AtanDown ^ 2) 0 q11EdgeS002G018082F03AtanP0 q11EdgeS002G018082F03AtanP1 q11EdgeS002G018082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ff10ec705ca059a7 : q11EdgeS002G018082F03AtanP2 = N3.frac (261257215109401389309482871257970007921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanP2_exact : (q11EdgeS002G018082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G018082F03AtanP2 = N3.frac (261257215109401389309482871257970007921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ff10ec705ca059a7
  have hBridge2 : q11EdgeS002G018082F03AtanP1 = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_81db426d5a8b2ef3
  have hBridge3 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge10 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16163453068865000089 : Int) * (16163453068865000089 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (261257215109401389309482871257970007921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F03AtanP1 * (q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (261257215109401389309482871257970007921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (261257215109401389309482871257970007921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (261257215109401389309482871257970007921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F03AtanP1 * (q11EdgeS002G018082F03AtanDown ^ 2)) = q11EdgeS002G018082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03AtanDown ^ 2) 1 q11EdgeS002G018082F03AtanP1 q11EdgeS002G018082F03AtanP2 q11EdgeS002G018082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f51b43e88a61354a : q11EdgeS002G018082F03AtanP3 = N3.frac (4222818735323177355999347663417510676164791350438995704969) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanP3_exact : (q11EdgeS002G018082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G018082F03AtanP3 = N3.frac (4222818735323177355999347663417510676164791350438995704969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f51b43e88a61354a
  have hBridge2 : q11EdgeS002G018082F03AtanP2 = N3.frac (261257215109401389309482871257970007921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ff10ec705ca059a7
  have hBridge3 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge10 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (261257215109401389309482871257970007921 : Int) * (16163453068865000089 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4222818735323177355999347663417510676164791350438995704969 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F03AtanP2 * (q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (4222818735323177355999347663417510676164791350438995704969) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4222818735323177355999347663417510676164791350438995704969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4222818735323177355999347663417510676164791350438995704969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F03AtanP2 * (q11EdgeS002G018082F03AtanDown ^ 2)) = q11EdgeS002G018082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03AtanDown ^ 2) 2 q11EdgeS002G018082F03AtanP2 q11EdgeS002G018082F03AtanP3 q11EdgeS002G018082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_db7c88f945d3ac5b : q11EdgeS002G018082F03AtanP4 = N3.frac (68255332446720029588221200052966614716376640005874042971116167368760802742241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanP4_exact : (q11EdgeS002G018082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G018082F03AtanP4 = N3.frac (68255332446720029588221200052966614716376640005874042971116167368760802742241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_db7c88f945d3ac5b
  have hBridge2 : q11EdgeS002G018082F03AtanP3 = N3.frac (4222818735323177355999347663417510676164791350438995704969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f51b43e88a61354a
  have hBridge3 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge10 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4222818735323177355999347663417510676164791350438995704969 : Int) * (16163453068865000089 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (68255332446720029588221200052966614716376640005874042971116167368760802742241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F03AtanP3 * (q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (68255332446720029588221200052966614716376640005874042971116167368760802742241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68255332446720029588221200052966614716376640005874042971116167368760802742241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (68255332446720029588221200052966614716376640005874042971116167368760802742241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F03AtanP3 * (q11EdgeS002G018082F03AtanDown ^ 2)) = q11EdgeS002G018082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03AtanDown ^ 2) 3 q11EdgeS002G018082F03AtanP3 q11EdgeS002G018082F03AtanP4 q11EdgeS002G018082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1852a5f790d1edae : q11EdgeS002G018082F03AtanP5 = N3.frac (1103241862702337677425922146010658962536494878190170841245653458533803593645535094837137909059449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanP5_exact : (q11EdgeS002G018082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G018082F03AtanP5 = N3.frac (1103241862702337677425922146010658962536494878190170841245653458533803593645535094837137909059449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1852a5f790d1edae
  have hBridge2 : q11EdgeS002G018082F03AtanP4 = N3.frac (68255332446720029588221200052966614716376640005874042971116167368760802742241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_db7c88f945d3ac5b
  have hBridge3 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge10 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68255332446720029588221200052966614716376640005874042971116167368760802742241 : Int) * (16163453068865000089 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1103241862702337677425922146010658962536494878190170841245653458533803593645535094837137909059449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F03AtanP4 * (q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (1103241862702337677425922146010658962536494878190170841245653458533803593645535094837137909059449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1103241862702337677425922146010658962536494878190170841245653458533803593645535094837137909059449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1103241862702337677425922146010658962536494878190170841245653458533803593645535094837137909059449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F03AtanP4 * (q11EdgeS002G018082F03AtanDown ^ 2)) = q11EdgeS002G018082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03AtanDown ^ 2) 4 q11EdgeS002G018082F03AtanP4 q11EdgeS002G018082F03AtanP5 q11EdgeS002G018082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bfe841a83e061d7a : q11EdgeS002G018082F03AtanP6 = N3.frac (17832198071396439012388063525146605515918496198391918906758740272605713589914247451158915388012803665281229291290961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanP6_exact : (q11EdgeS002G018082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G018082F03AtanP6 = N3.frac (17832198071396439012388063525146605515918496198391918906758740272605713589914247451158915388012803665281229291290961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bfe841a83e061d7a
  have hBridge2 : q11EdgeS002G018082F03AtanP5 = N3.frac (1103241862702337677425922146010658962536494878190170841245653458533803593645535094837137909059449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1852a5f790d1edae
  have hBridge3 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4020379717 : Int) * (4020379717 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16163453068865000089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F03AtanDown ^ 2) = (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanDown) := pow_two q11EdgeS002G018082F03AtanDown
  have hBridge10 : (q11EdgeS002G018082F03AtanDown ^ 2) = N3.frac (16163453068865000089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1103241862702337677425922146010658962536494878190170841245653458533803593645535094837137909059449 : Int) * (16163453068865000089 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (17832198071396439012388063525146605515918496198391918906758740272605713589914247451158915388012803665281229291290961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F03AtanP5 * (q11EdgeS002G018082F03AtanDown ^ 2)) = N3.frac (17832198071396439012388063525146605515918496198391918906758740272605713589914247451158915388012803665281229291290961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17832198071396439012388063525146605515918496198391918906758740272605713589914247451158915388012803665281229291290961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (17832198071396439012388063525146605515918496198391918906758740272605713589914247451158915388012803665281229291290961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F03AtanP5 * (q11EdgeS002G018082F03AtanDown ^ 2)) = q11EdgeS002G018082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F03AtanDown ^ 2) 5 q11EdgeS002G018082F03AtanP5 q11EdgeS002G018082F03AtanP6 q11EdgeS002G018082F03AtanP5_exact hBridge19
def q11EdgeS002G018082F03AtanSeries : QI := ⟨((8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723 : Rat) / (45045 * 2 ^ 481)), ((8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G018082F03AtanShifted : QI := ⟨((8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723 : Rat) / (45045 * 2 ^ 481)), ((8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G018082F03AtanPositive : QI := ⟨((8269189090943591506944686578560034761106428616292967868462002874057482909146448455638329622405741504019069789876816681687892339907569367577735787923130600299731639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8269189090948470214261127220035252992576511944452413298186627875781400484266667321131516880189606481430515152511930321581902780407204217276204511923960972311225673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G018082F03AtanValue : QI := ⟨((1694954957555 : Rat) / 1099511627776), ((1694954957557 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_020d1d4e0068276d : q11EdgeS002G018082F03AtanSeries.lo = N3.frac (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7097c30b9b918a90 : q11EdgeS002G018082F03AtanSeries.hi = N3.frac (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanSeries_exact : atser q11EdgeS002G018082F03AtanRatio = q11EdgeS002G018082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082F03AtanRatio q11EdgeS002G018082F03AtanDown q11EdgeS002G018082F03AtanUp q11EdgeS002G018082F03AtanH0 q11EdgeS002G018082F03AtanP6 q11EdgeS002G018082F03AtanSeries
    q11EdgeS002G018082F03AtanDown_exact q11EdgeS002G018082F03AtanUp_exact q11EdgeS002G018082F03AtanH0_exact q11EdgeS002G018082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F03AtanDown = N3.frac (4020379717) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G018082F03AtanUp = N3.frac (32163037737) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082F03AtanH0 = N3.frac (8330629257945560082880636207431176866891185085923329766412776669709310031911871529070344992095306759471163450357277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c296855c88314d47
  have hBridge7 : q11EdgeS002G018082F03AtanP6 = N3.frac (17832198071396439012388063525146605515918496198391918906758740272605713589914247451158915388012803665281229291290961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bfe841a83e061d7a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4020379717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4020379717 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4020379717 : Int) * (8330629257945560082880636207431176866891185085923329766412776669709310031911871529070344992095306759471163450357277 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (33492292898491090847418148740412108149088929365539057209988275172550118338363111026984190872412496626670863182208132854150609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanH0) = N3.frac (33492292898491090847418148740412108149088929365539057209988275172550118338363111026984190872412496626670863182208132854150609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4020379717 : Int) * (17832198071396439012388063525146605515918496198391918906758740272605713589914247451158915388012803665281229291290961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (71692207435768761271432482329406932267599042741156478789441653604455061655202496221958251569685860792199911343532464349838037 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanP6) = N3.frac (71692207435768761271432482329406932267599042741156478789441653604455061655202496221958251569685860792199911343532464349838037) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (71692207435768761271432482329406932267599042741156478789441653604455061655202496221958251569685860792199911343532464349838037 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (71692207435768761271432482329406932267599042741156478789441653604455061655202496221958251569685860792199911343532464349838037 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanP6) / (13 : Rat)) = N3.frac (71692207435768761271432482329406932267599042741156478789441653604455061655202496221958251569685860792199911343532464349838037) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((33492292898491090847418148740412108149088929365539057209988275172550118338363111026984190872412496626670863182208132854150609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (71692207435768761271432482329406932267599042741156478789441653604455061655202496221958251569685860792199911343532464349838037 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanH0) - ((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanP6) / (13 : Rat))) = N3.frac (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((33492292898491090847418148740412108149088929365539057209988275172550118338363111026984190872412496626670863182208132854150609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (71692207435768761271432482329406932267599042741156478789441653604455061655202496221958251569685860792199911343532464349838037 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8224469833750943136682184487645662490040446585837783701386049411557926756549342367864388854106436617960916573245701086381356734539734132719612923133 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanH0) + ((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanP6) / (13 : Rat))) = N3.frac (8224469833750943136682184487645662490040446585837783701386049411557926756549342367864388854106436617960916573245701086381356734539734132719612923133) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32163037737 : Int) * 137438953472 - (4020379717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G018082F03AtanUp - q11EdgeS002G018082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8224469833750943136682184487645662490040446585837783701386049411557926756549342367864388854106436617960916573245701086381356734539734132719612923133 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanH0) + ((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G018082F03AtanUp - q11EdgeS002G018082F03AtanDown)) = N3.frac (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082F03AtanSeries.lo = N3.frac (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_020d1d4e0068276d
  have hBridge52 : q11EdgeS002G018082F03AtanSeries.hi = N3.frac (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7097c30b9b918a90
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanH0) - ((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanP6) / (13 : Rat))) = q11EdgeS002G018082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanH0) + ((q11EdgeS002G018082F03AtanDown * q11EdgeS002G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G018082F03AtanUp - q11EdgeS002G018082F03AtanDown)) = q11EdgeS002G018082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_75641833bc8c62c1 : q11EdgeS002G018082F03AtanShifted.lo = N3.frac (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02c62492306736e4 : q11EdgeS002G018082F03AtanShifted.hi = N3.frac (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanShifted_exact : atanS q11EdgeS002G018082F03AtanReduced = q11EdgeS002G018082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082F03AtanReduced q11EdgeS002G018082F03AtanRatio q11EdgeS002G018082F03AtanIndex q11EdgeS002G018082F03AtanSeries q11EdgeS002G018082F03AtanShifted
    q11EdgeS002G018082F03AtanIndex_exact q11EdgeS002G018082F03AtanRatio_exact q11EdgeS002G018082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F03AtanSeries.lo = N3.frac (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_020d1d4e0068276d
  have hBridge5 : q11EdgeS002G018082F03AtanSeries.hi = N3.frac (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7097c30b9b918a90
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082F03AtanSeries.lo) = N3.frac (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082F03AtanSeries.hi) = N3.frac (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082F03AtanShifted.lo = N3.frac (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_75641833bc8c62c1
  have hBridge17 : q11EdgeS002G018082F03AtanShifted.hi = N3.frac (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_02c62492306736e4
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082F03AtanSeries.lo) = q11EdgeS002G018082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082F03AtanSeries.hi) = q11EdgeS002G018082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b50b64ddd6ac08a9 : q11EdgeS002G018082F03AtanPositive.lo = N3.frac (8269189090943591506944686578560034761106428616292967868462002874057482909146448455638329622405741504019069789876816681687892339907569367577735787923130600299731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e53aad868318592 : q11EdgeS002G018082F03AtanPositive.hi = N3.frac (8269189090948470214261127220035252992576511944452413298186627875781400484266667321131516880189606481430515152511930321581902780407204217276204511923960972311225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F03AtanPositive_exact : atanP q11EdgeS002G018082F03AtanMagnitude = q11EdgeS002G018082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082F03AtanMagnitude q11EdgeS002G018082F03AtanReduced q11EdgeS002G018082F03AtanShifted q11EdgeS002G018082F03AtanPositive
    q11EdgeS002G018082F03AtanReduced_exact q11EdgeS002G018082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F03AtanMagnitude = N3.frac (154312298195762244607) (4513960693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt7 : (1 : Int) * 4513960693750000000 < (154312298195762244607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149798337502012244606 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082F03AtanShifted.lo = N3.frac (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_75641833bc8c62c1
  have hBridge24 : q11EdgeS002G018082F03AtanShifted.hi = N3.frac (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_02c62492306736e4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8224469834006727904931368959401867887902283806540594444293551302381205866096935311091482677983220023268740634266674115957561890672672149363057822973 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8269189090943591506944686578560034761106428616292967868462002874057482909146448455638329622405741504019069789876816681687892339907569367577735787923130600299731639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082F03AtanShifted.hi) = N3.frac (8269189090943591506944686578560034761106428616292967868462002874057482909146448455638329622405741504019069789876816681687892339907569367577735787923130600299731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8224469833750943136185357490115784974429419483294993660771588045361712358538511708385515276835883319142745889867778071091411348929054154775235326723 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8269189090948470214261127220035252992576511944452413298186627875781400484266667321131516880189606481430515152511930321581902780407204217276204511923960972311225673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082F03AtanShifted.lo) = N3.frac (8269189090948470214261127220035252992576511944452413298186627875781400484266667321131516880189606481430515152511930321581902780407204217276204511923960972311225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082F03AtanPositive.lo = N3.frac (8269189090943591506944686578560034761106428616292967868462002874057482909146448455638329622405741504019069789876816681687892339907569367577735787923130600299731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b50b64ddd6ac08a9
  have hBridge46 : q11EdgeS002G018082F03AtanPositive.hi = N3.frac (8269189090948470214261127220035252992576511944452413298186627875781400484266667321131516880189606481430515152511930321581902780407204217276204511923960972311225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e53aad868318592
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8269189090943591506944686578560034761106428616292967868462002874057482909146448455638329622405741504019069789876816681687892339907569367577735787923130600299731639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8269189090943591506944686578560034761106428616292967868462002874057482909146448455638329622405741504019069789876816681687892339907569367577735787923130600299731639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082F03AtanShifted.hi) = q11EdgeS002G018082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8269189090948470214261127220035252992576511944452413298186627875781400484266667321131516880189606481430515152511930321581902780407204217276204511923960972311225673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8269189090948470214261127220035252992576511944452413298186627875781400484266667321131516880189606481430515152511930321581902780407204217276204511923960972311225673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082F03AtanShifted.lo) = q11EdgeS002G018082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082F03AtanValue_exact : atanI q11EdgeS002G018082F03AtanArgument = q11EdgeS002G018082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082F03AtanArgument q11EdgeS002G018082F03AtanMagnitude q11EdgeS002G018082F03AtanPositive q11EdgeS002G018082F03AtanValue
    q11EdgeS002G018082F03AtanMagnitude_exact q11EdgeS002G018082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F03AtanArgument = N3.frac (154312298195762244607) (4513960693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt7 : (0 : Int) * 4513960693750000000 ≤ (154312298195762244607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154312298195762244607 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082F03AtanPositive.lo = N3.frac (8269189090943591506944686578560034761106428616292967868462002874057482909146448455638329622405741504019069789876816681687892339907569367577735787923130600299731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b50b64ddd6ac08a9
  have hBridge10 : q11EdgeS002G018082F03AtanPositive.hi = N3.frac (8269189090948470214261127220035252992576511944452413298186627875781400484266667321131516880189606481430515152511930321581902780407204217276204511923960972311225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e53aad868318592
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694954957555 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8269189090943591506944686578560034761106428616292967868462002874057482909146448455638329622405741504019069789876816681687892339907569367577735787923130600299731639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5272080962496595214701036829566034224986070829076193565241352800928631428633986360616620837126744610849714646067518598491701647951376661384624697393967892858404864 rfl
  have hInt13 : (8269189090943591506944686578560034761106428616292967868462002874057482909146448455638329622405741504019069789876816681687892339907569367577735787923130600299731639 : Int) * 1099511627776 < ((1694954957555 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92114420536541918423659795801442285727338722023340488196861510530904932111876308691819882954393841332841663150459357453330626846960924507932102606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G018082F03AtanPositive.lo) = N3.frac (1694954957555) 1099511627776 := root129_rdn_cert (1694954957555 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694954957557 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8269189090948470214261127220035252992576511944452413298186627875781400484266667321131516880189606481430515152511930321581902780407204217276204511923960972311225673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5272081002405788516475155852701827305224083783942910588454557661555698755686442535627287819301367722487565271453252189038977698733488576270749403411404597911093247 rfl
  have hInt17 : (8269189090948470214261127220035252992576511944452413298186627875781400484266667321131516880189606481430515152511930321581902780407204217276204511923960972311225673 : Int) * 1099511627776 ≤ (1694954957557 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92114380627348616649540772665649205489325767156623464983656649903837605059420133681152900779770729694991037764725766906054576064849009621807396588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G018082F03AtanPositive.hi) = N3.frac (1694954957557) 1099511627776 := root129_rup_cert (1694954957557 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082F03AtanValue.lo = N3.frac (1694954957555) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G018082F03AtanValue.hi = N3.frac (1694954957557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694954957555 : Int) * 1099511627776 = (1694954957555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082F03AtanPositive.lo) = q11EdgeS002G018082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694954957557 : Int) * 1099511627776 = (1694954957557 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082F03AtanPositive.hi) = q11EdgeS002G018082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082F03 : EV := ⟨⟨((2653087211729 : Rat) / 549755813888), ((5306174423465 : Rat) / 1099511627776)⟩, ⟨((3901056872355 : Rat) / 2199023255552), ((3901056872357 : Rat) / 2199023255552)⟩, ⟨((1694954957555 : Rat) / 1099511627776), ((1694954957557 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G018082F03AtU_exact : edge q11EdgeS002G018082F03U q11EdgeS002G018082Y = q11EdgeS002G018082F03 := by
  refine q11Edge082_exact q11EdgeS002G018082F03U q11EdgeS002G018082Y q11EdgeS002G018082F03LogArgument q11EdgeS002G018082F03AtanArgument q11EdgeS002G018082F03LogValue q11EdgeS002G018082F03AtanValue q11EdgeS002G018082F03
    q11EdgeS002G018082F03LogArgument_exact q11EdgeS002G018082F03AtanArgument_exact q11EdgeS002G018082F03LogValue_exact q11EdgeS002G018082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F03U = N3.frac (462936894587286733821) (78572607196634645000) := rfl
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
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (462936894587286733821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462936894587286733821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082F03LogValue.lo = N3.frac (3901056872355) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G018082F03LogValue.hi = N3.frac (3901056872357) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3901056872355 : Int) * (2199023255552 : Int) = (3901056872355 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.lo) = N3.frac (3901056872355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3901056872357 : Int) * (2199023255552 : Int) = (3901056872357 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.hi) = N3.frac (3901056872357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082F03AtanValue.lo = N3.frac (1694954957555) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G018082F03AtanValue.hi = N3.frac (1694954957557) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3901056872355 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702033616803 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.lo) - (1 : Rat)) = N3.frac (1702033616803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (462936894587286733821 : Int) * (1702033616803 : Int) * (172782990474752021266211799040000 : Int) = (787934157045948793547777373994263 : Int) * 78572607196634645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.lo) - (1 : Rat))) = N3.frac (787934157045948793547777373994263) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (1694954957555 : Int) * (1079893690467200132913823744 : Int) = (286911002102998860141796875 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082F03AtanValue.lo) = N3.frac (286911002102998860141796875) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((787934157045948793547777373994263 : Int) * 1079893690467200132913823744 + (286911002102998860141796875 : Int) * 172782990474752021266211799040000) * (172782990474752021266211799040000 : Int) = (833839917382428611170464873994263 : Int) * 172782990474752021266211799040000 * 1079893690467200132913823744 := rfl
  have hBridge57 : ((q11EdgeS002G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F03AtanValue.lo)) = N3.frac (833839917382428611170464873994263) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3901056872357 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702033616805 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.hi) - (1 : Rat)) = N3.frac (1702033616805) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (462936894587286733821 : Int) * (1702033616805 : Int) * (34556598094950404253242359808000 : Int) = (157586831409374933467390389492381 : Int) * 78572607196634645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.hi) - (1 : Rat))) = N3.frac (157586831409374933467390389492381) (34556598094950404253242359808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (1694954957557 : Int) * (1079893690467200132913823744 : Int) = (286911002103337407193828125 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082F03AtanValue.hi) = N3.frac (286911002103337407193828125) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((157586831409374933467390389492381 : Int) * 1079893690467200132913823744 + (286911002103337407193828125 : Int) * 34556598094950404253242359808000) * (34556598094950404253242359808000 : Int) = (166767983476681730497592889492381 : Int) * 34556598094950404253242359808000 * 1079893690467200132913823744 := rfl
  have hBridge77 : ((q11EdgeS002G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F03AtanValue.hi)) = N3.frac (166767983476681730497592889492381) (34556598094950404253242359808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172782990474752021266211799040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5306174423458 : Int) * 172782990474752021266211799040000 ≤ (833839917382428611170464873994263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43027220391262313273884135129088 rfl
  have hInt80 : (833839917382428611170464873994263 : Int) * 1099511627776 < ((5306174423458 : Int)+1) * 172782990474752021266211799040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129755770083489707992327663910911 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F03AtanValue.lo))) = N3.frac (5306174423458) 1099511627776 := root129_rdn_cert (5306174423458 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34556598094950404253242359808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5306174423465 : Int)-1) * 34556598094950404253242359808000 < (166767983476681730497592889492381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16779220366888368653873925062655 rfl
  have hInt84 : (166767983476681730497592889492381 : Int) * 1099511627776 ≤ (5306174423465 : Int) * 34556598094950404253242359808000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17777377728062035599368434745344 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F03AtanValue.hi))) = N3.frac (5306174423465) 1099511627776 := root129_rup_cert (5306174423465 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082F03.g.lo = N3.frac (2653087211729) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5306174423458 : Int) * 549755813888 = (2653087211729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F03AtanValue.lo))) = q11EdgeS002G018082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082F03.g.hi = N3.frac (5306174423465) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5306174423465 : Int) * 1099511627776 = (5306174423465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F03AtanValue.hi))) = q11EdgeS002G018082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082F03.l.lo = N3.frac (3901056872355) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3901056872355 : Int) * 2199023255552 = (3901056872355 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.lo) = q11EdgeS002G018082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082F03.l.hi = N3.frac (3901056872357) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3901056872357 : Int) * 2199023255552 = (3901056872357 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F03LogValue.hi) = q11EdgeS002G018082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082F03.a.lo = N3.frac (1694954957555) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694954957555 : Int) * 1099511627776 = (1694954957555 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G018082F03AtanValue.lo = q11EdgeS002G018082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082F03.a.hi = N3.frac (1694954957557) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694954957557 : Int) * 1099511627776 = (1694954957557 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G018082F03AtanValue.hi = q11EdgeS002G018082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082F03_exact : edge (q11EdgeS002G018082X + frequencyEdge 3) q11EdgeS002G018082Y = q11EdgeS002G018082F03 := by
  rw [q11EdgeS002G018082F03U_exact]
  exact q11EdgeS002G018082F03AtU_exact

end Li2Lean.P0.Q11Data
end
