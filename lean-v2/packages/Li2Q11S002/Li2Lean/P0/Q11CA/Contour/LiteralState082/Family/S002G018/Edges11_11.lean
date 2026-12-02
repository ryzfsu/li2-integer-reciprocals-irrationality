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
def q11EdgeS002G018082F02U : Rat := ((384364287390652088821 : Rat) / 78572607196634645000)
def q11EdgeS002G018082F02LogArgument : Rat := ((147919287991626272153699288254210473170041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082F02AtanArgument : Rat := ((384364287390652088821 : Rat) / 13541882081250000000)
theorem q11EdgeS002G018082F02U_exact : q11EdgeS002G018082X + frequencyEdge 2 = q11EdgeS002G018082F02U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 2 + (5 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (384364287390652088821 : Int) * 78572607196634645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G018082X + frequencyEdge 2) = N3.frac (384364287390652088821) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082F02U = N3.frac (384364287390652088821) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384364287390652088821 : Int) * 78572607196634645000 = (384364287390652088821 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X + frequencyEdge 2) = q11EdgeS002G018082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082F02LogArgument_exact : q11EdgeS002G018082F02U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082F02LogArgument := by
  have hBridge1 : q11EdgeS002G018082F02U = N3.frac (384364287390652088821) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384364287390652088821 : Int) * (384364287390652088821 : Int) * (6173654601676642407004213614276025000000 : Int) = (147735905421323792322097725754210473170041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082F02U * q11EdgeS002G018082F02U) = N3.frac (147735905421323792322097725754210473170041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02U ^ 2) = (q11EdgeS002G018082F02U * q11EdgeS002G018082F02U) := pow_two q11EdgeS002G018082F02U
  have hBridge8 : (q11EdgeS002G018082F02U ^ 2) = N3.frac (147735905421323792322097725754210473170041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((147735905421323792322097725754210473170041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (147919287991626272153699288254210473170041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082F02U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (147919287991626272153699288254210473170041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082F02LogArgument = N3.frac (147919287991626272153699288254210473170041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147919287991626272153699288254210473170041 : Int) * 6173654601676642407004213614276025000000 = (147919287991626272153699288254210473170041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082F02U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082F02AtanArgument_exact : q11EdgeS002G018082F02U / q11EdgeS002G018082Y = q11EdgeS002G018082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G018082F02U = N3.frac (384364287390652088821) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (384364287390652088821 : Int) * 15714521439326929 * (13541882081250000000 : Int) = (384364287390652088821 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082F02U / q11EdgeS002G018082Y) = N3.frac (384364287390652088821) (13541882081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082F02AtanArgument = N3.frac (384364287390652088821) (13541882081250000000) := rfl
  have hInt10 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384364287390652088821 : Int) * 13541882081250000000 = (384364287390652088821 : Int) * 13541882081250000000 := rfl
  have hBridge13 : (q11EdgeS002G018082F02U / q11EdgeS002G018082Y) = q11EdgeS002G018082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082F02LogK : Int := 5
def q11EdgeS002G018082F02LogDown : Rat := ((823251115083 : Rat) / 1099511627776)
def q11EdgeS002G018082F02LogUp : Rat := ((205812778771 : Rat) / 274877906944)
def q11EdgeS002G018082F02LogY : Rat := ((-276260512693 : Rat) / 1922762742859)
theorem q11EdgeS002G018082F02LogK_exact : logRed q11EdgeS002G018082F02LogArgument = q11EdgeS002G018082F02LogK := by
  have hBridge1 : q11EdgeS002G018082F02LogArgument = N3.frac (147919287991626272153699288254210473170041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (361835853579387182373424305476840527561 : Int) * 147919287991626272153699288254210473170041 + (-8669500528385510309672780870414799129060 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082F02LogArgument.num = (147919287991626272153699288254210473170041 : Int) ∧ q11EdgeS002G018082F02LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (361835853579387182373424305476840527561) (-8669500528385510309672780870414799129060) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 147919287991626272153699288254210473170041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147919287991626272153699288254210473170041 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147919287991626272153699288254210473170041 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (147919287991626272153699288254210473170041 : Int) * 1 * (98778473626826278512067417828416400000000 : Int) = (147919287991626272153699288254210473170041 : Int) * 6173654601676642407004213614276025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082F02LogArgument / pow2z (4 : Int)) = N3.frac (147919287991626272153699288254210473170041) (98778473626826278512067417828416400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (98778473626826278512067417828416400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98778473626826278512067417828416399999999 rfl
  have hInt41 : (4 : Int) * 98778473626826278512067417828416400000000 < (147919287991626272153699288254210473170041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48643969467573702412828193448965819510122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G018082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G018082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147919287991626272153699288254210473170041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G018082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G018082F02LogDown_exact : rdn (q11EdgeS002G018082F02LogArgument / pow2z q11EdgeS002G018082F02LogK) = q11EdgeS002G018082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G018082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F02LogArgument = N3.frac (147919287991626272153699288254210473170041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197556947253652557024134835656832800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147919287991626272153699288254210473170041 : Int) * 1 * (197556947253652557024134835656832800000000 : Int) = (147919287991626272153699288254210473170041 : Int) * 6173654601676642407004213614276025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F02LogArgument / pow2z q11EdgeS002G018082F02LogK) = N3.frac (147919287991626272153699288254210473170041) (197556947253652557024134835656832800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197556947253652557024134835656832800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823251115083 : Int) * 197556947253652557024134835656832800000000 ≤ (147919287991626272153699288254210473170041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177050338387438090567043312809832346658816 rfl
  have hInt18 : (147919287991626272153699288254210473170041 : Int) * 1099511627776 < ((823251115083 : Int)+1) * 197556947253652557024134835656832800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20506608866214466457091522847000453341183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082F02LogArgument / pow2z q11EdgeS002G018082F02LogK)) = N3.frac (823251115083) 1099511627776 := root129_rdn_cert (823251115083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082F02LogDown = N3.frac (823251115083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823251115083 : Int) * 1099511627776 = (823251115083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082F02LogArgument / pow2z q11EdgeS002G018082F02LogK)) = q11EdgeS002G018082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082F02LogUp_exact : rup (q11EdgeS002G018082F02LogArgument / pow2z q11EdgeS002G018082F02LogK) = q11EdgeS002G018082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G018082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F02LogArgument = N3.frac (147919287991626272153699288254210473170041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197556947253652557024134835656832800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147919287991626272153699288254210473170041 : Int) * 1 * (197556947253652557024134835656832800000000 : Int) = (147919287991626272153699288254210473170041 : Int) * 6173654601676642407004213614276025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F02LogArgument / pow2z q11EdgeS002G018082F02LogK) = N3.frac (147919287991626272153699288254210473170041) (197556947253652557024134835656832800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197556947253652557024134835656832800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823251115084 : Int)-1) * 197556947253652557024134835656832800000000 < (147919287991626272153699288254210473170041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177050338387438090567043312809832346658815 rfl
  have hInt18 : (147919287991626272153699288254210473170041 : Int) * 1099511627776 ≤ (823251115084 : Int) * 197556947253652557024134835656832800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20506608866214466457091522847000453341184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082F02LogArgument / pow2z q11EdgeS002G018082F02LogK)) = N3.frac (823251115084) 1099511627776 := root129_rup_cert (823251115084 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082F02LogUp = N3.frac (205812778771) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823251115084 : Int) * 274877906944 = (205812778771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082F02LogArgument / pow2z q11EdgeS002G018082F02LogK)) = q11EdgeS002G018082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082F02LogY_exact : logCoordinate q11EdgeS002G018082F02LogDown = q11EdgeS002G018082F02LogY := by
  have hBridge1 : q11EdgeS002G018082F02LogDown = N3.frac (823251115083) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((823251115083 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276260512693 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082F02LogDown - (1 : Rat)) = N3.frac (-276260512693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((823251115083 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922762742859 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082F02LogDown + (1 : Rat)) = N3.frac (1922762742859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-276260512693 : Int) * 1099511627776 * (1922762742859 : Int) = (-276260512693 : Int) * 1099511627776 * (1922762742859 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082F02LogDown - (1 : Rat)) / (q11EdgeS002G018082F02LogDown + (1 : Rat))) = N3.frac (-276260512693) (1922762742859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082F02LogDown = ((q11EdgeS002G018082F02LogDown - (1 : Rat)) / (q11EdgeS002G018082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082F02LogDown = N3.frac (-276260512693) (1922762742859) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt23 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-276260512693 : Int) * 1922762742859 = (-276260512693 : Int) * 1922762742859 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082F02LogDown = q11EdgeS002G018082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082F02LogH0 : Rat := ((31295727095542412681987478573147048350161583478728106256132640508213699559107660833535424746214829657764088096212528320923324 : Rat) / 31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045)
def q11EdgeS002G018082F02LogH1 : Rat := ((2837413791525493427070731885828358339786183888310761985329139303803392241057337751254709655773699471 : Rat) / 8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445)
def q11EdgeS002G018082F02LogH2 : Rat := ((461590477416256863332781787315490305271517944698248842746023398499325413344 : Rat) / 2273875610004275581743805562882132600725480531950210462386510453432906257845)
def q11EdgeS002G018082F02LogH3 : Rat := ((17859976274611842951183468765195358384936949006395 : Rat) / 123011383358697936555945974574828143290721655979449)
def q11EdgeS002G018082F02LogH4 : Rat := ((3759460096041264312494812 : Rat) / 33273149087939984599444929)
def q11EdgeS002G018082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082F02LogP1 : Rat := ((76319870873399214112249 : Rat) / 3697016565326664955493881)
def q11EdgeS002G018082F02LogP2 : Rat := ((5824722690132329721124205387154172757171838001 : Rat) / 13667931484299770728438441619425349254524628442161)
def q11EdgeS002G018082F02LogP3 : Rat := ((444542083584257907096697240664290195166387357334144780828512857774249 : Rat) / 50530569111206124038751234730714057793899567376671343608589121187397916841)
def q11EdgeS002G018082F02LogP4 : Rat := ((33927394416942403958404574008647099143230374374940703466421595009884989299772605812587676001 : Rat) / 186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921)
def q11EdgeS002G018082F02LogP5 : Rat := ((2589334360971929688226722492193737017572614175320916377993263493739486595972265808262320255354522625217217257436249 : Rat) / 690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401)
def q11EdgeS002G018082F02LogP6 : Rat := ((197617664077433343401329849575524638047222049317529741385371661582584206111673197686501361433700052223193281402514999037692951638247514001 : Rat) / 2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281)
theorem q11EdgeS002G018082F02LogH6_exact : hsum (q11EdgeS002G018082F02LogY ^ 2) 6 0 = q11EdgeS002G018082F02LogH6 := by
  have hBridge1 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt2 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge6 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge8 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082F02LogH5_exact : hsum (q11EdgeS002G018082F02LogY ^ 2) 5 1 = q11EdgeS002G018082F02LogH5 := by
  have hBridge1 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt2 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge6 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge8 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76319870873399214112249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3697016565326664955493881 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH6)) = q11EdgeS002G018082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 5 0 q11EdgeS002G018082F02LogH6 q11EdgeS002G018082F02LogH5 q11EdgeS002G018082F02LogH6_exact hBridge32
theorem q11EdgeS002G018082F02LogH4_exact : hsum (q11EdgeS002G018082F02LogY ^ 2) 4 2 = q11EdgeS002G018082F02LogH4 := by
  have hBridge1 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt2 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge6 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge8 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F02LogH4 = N3.frac (3759460096041264312494812) (33273149087939984599444929) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76319870873399214112249 : Int) * (1 : Int) * (3697016565326664955493881 : Int) = (6938170079399928555659 : Int) * 3697016565326664955493881 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH5) = N3.frac (6938170079399928555659) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33273149087939984599444929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3697016565326664955493881 + (6938170079399928555659 : Int) * 9) * (33273149087939984599444929 : Int) = (3759460096041264312494812 : Int) * 9 * 3697016565326664955493881 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH5)) = N3.frac (3759460096041264312494812) (33273149087939984599444929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33273149087939984599444929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33273149087939984599444929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3759460096041264312494812 : Int) * 33273149087939984599444929 = (3759460096041264312494812 : Int) * 33273149087939984599444929 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH5)) = q11EdgeS002G018082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 4 1 q11EdgeS002G018082F02LogH5 q11EdgeS002G018082F02LogH4 q11EdgeS002G018082F02LogH5_exact hBridge32
theorem q11EdgeS002G018082F02LogH3_exact : hsum (q11EdgeS002G018082F02LogY ^ 2) 3 3 = q11EdgeS002G018082F02LogH3 := by
  have hBridge1 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt2 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge6 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge8 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F02LogH3 = N3.frac (17859976274611842951183468765195358384936949006395) (123011383358697936555945974574828143290721655979449) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F02LogH4 = N3.frac (3759460096041264312494812) (33273149087939984599444929) := rfl
  have hInt19 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33273149087939984599444929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123011383358697936555945974574828143290721655979449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76319870873399214112249 : Int) * (3759460096041264312494812 : Int) * (123011383358697936555945974574828143290721655979449 : Int) = (286921509083566300334043825934195057690998152188 : Int) * 3697016565326664955493881 * 33273149087939984599444929 := rfl
  have hBridge23 : ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH4) = N3.frac (286921509083566300334043825934195057690998152188) (123011383358697936555945974574828143290721655979449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123011383358697936555945974574828143290721655979449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123011383358697936555945974574828143290721655979449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123011383358697936555945974574828143290721655979449 + (286921509083566300334043825934195057690998152188 : Int) * 7) * (123011383358697936555945974574828143290721655979449 : Int) = (17859976274611842951183468765195358384936949006395 : Int) * 7 * 123011383358697936555945974574828143290721655979449 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH4)) = N3.frac (17859976274611842951183468765195358384936949006395) (123011383358697936555945974574828143290721655979449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123011383358697936555945974574828143290721655979449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123011383358697936555945974574828143290721655979449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17859976274611842951183468765195358384936949006395 : Int) * 123011383358697936555945974574828143290721655979449 = (17859976274611842951183468765195358384936949006395 : Int) * 123011383358697936555945974574828143290721655979449 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH4)) = q11EdgeS002G018082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 3 2 q11EdgeS002G018082F02LogH4 q11EdgeS002G018082F02LogH3 q11EdgeS002G018082F02LogH4_exact hBridge32
theorem q11EdgeS002G018082F02LogH2_exact : hsum (q11EdgeS002G018082F02LogY ^ 2) 2 4 = q11EdgeS002G018082F02LogH2 := by
  have hBridge1 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt2 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge6 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge8 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F02LogH2 = N3.frac (461590477416256863332781787315490305271517944698248842746023398499325413344) (2273875610004275581743805562882132600725480531950210462386510453432906257845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F02LogH3 = N3.frac (17859976274611842951183468765195358384936949006395) (123011383358697936555945974574828143290721655979449) := rfl
  have hInt19 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123011383358697936555945974574828143290721655979449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454775122000855116348761112576426520145096106390042092477302090686581251569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76319870873399214112249 : Int) * (17859976274611842951183468765195358384936949006395 : Int) * (454775122000855116348761112576426520145096106390042092477302090686581251569 : Int) = (1363071083080349396804134947812757025284367661641350053744261562548832355 : Int) * 3697016565326664955493881 * 123011383358697936555945974574828143290721655979449 := rfl
  have hBridge23 : ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH3) = N3.frac (1363071083080349396804134947812757025284367661641350053744261562548832355) (454775122000855116348761112576426520145096106390042092477302090686581251569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454775122000855116348761112576426520145096106390042092477302090686581251569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2273875610004275581743805562882132600725480531950210462386510453432906257845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 454775122000855116348761112576426520145096106390042092477302090686581251569 + (1363071083080349396804134947812757025284367661641350053744261562548832355 : Int) * 5) * (2273875610004275581743805562882132600725480531950210462386510453432906257845 : Int) = (461590477416256863332781787315490305271517944698248842746023398499325413344 : Int) * 5 * 454775122000855116348761112576426520145096106390042092477302090686581251569 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH3)) = N3.frac (461590477416256863332781787315490305271517944698248842746023398499325413344) (2273875610004275581743805562882132600725480531950210462386510453432906257845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2273875610004275581743805562882132600725480531950210462386510453432906257845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2273875610004275581743805562882132600725480531950210462386510453432906257845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (461590477416256863332781787315490305271517944698248842746023398499325413344 : Int) * 2273875610004275581743805562882132600725480531950210462386510453432906257845 = (461590477416256863332781787315490305271517944698248842746023398499325413344 : Int) * 2273875610004275581743805562882132600725480531950210462386510453432906257845 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH3)) = q11EdgeS002G018082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 2 3 q11EdgeS002G018082F02LogH3 q11EdgeS002G018082F02LogH2 q11EdgeS002G018082F02LogH3_exact hBridge32
theorem q11EdgeS002G018082F02LogH1_exact : hsum (q11EdgeS002G018082F02LogY ^ 2) 1 5 = q11EdgeS002G018082F02LogH1 := by
  have hBridge1 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt2 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge6 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge8 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F02LogH1 = N3.frac (2837413791525493427070731885828358339786183888310761985329139303803392241057337751254709655773699471) (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F02LogH2 = N3.frac (461590477416256863332781787315490305271517944698248842746023398499325413344) (2273875610004275581743805562882132600725480531950210462386510453432906257845) := rfl
  have hInt19 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2273875610004275581743805562882132600725480531950210462386510453432906257845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76319870873399214112249 : Int) * (461590477416256863332781787315490305271517944698248842746023398499325413344 : Int) * (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 : Int) = (35228525632799419913222237502740319211688389735177841668795572995646882858428321283025489938450656 : Int) * 3697016565326664955493881 * 2273875610004275581743805562882132600725480531950210462386510453432906257845 := rfl
  have hBridge23 : ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH2) = N3.frac (35228525632799419913222237502740319211688389735177841668795572995646882858428321283025489938450656) (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 + (35228525632799419913222237502740319211688389735177841668795572995646882858428321283025489938450656 : Int) * 3) * (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 : Int) = (2837413791525493427070731885828358339786183888310761985329139303803392241057337751254709655773699471 : Int) * 3 * 8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH2)) = N3.frac (2837413791525493427070731885828358339786183888310761985329139303803392241057337751254709655773699471) (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2837413791525493427070731885828358339786183888310761985329139303803392241057337751254709655773699471 : Int) * 8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 = (2837413791525493427070731885828358339786183888310761985329139303803392241057337751254709655773699471 : Int) * 8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH2)) = q11EdgeS002G018082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 1 4 q11EdgeS002G018082F02LogH2 q11EdgeS002G018082F02LogH1 q11EdgeS002G018082F02LogH2_exact hBridge32
theorem q11EdgeS002G018082F02LogH0_exact : hsum (q11EdgeS002G018082F02LogY ^ 2) 0 6 = q11EdgeS002G018082F02LogH0 := by
  have hBridge1 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt2 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge6 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge8 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F02LogH0 = N3.frac (31295727095542412681987478573147048350161583478728106256132640508213699559107660833535424746214829657764088096212528320923324) (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F02LogH1 = N3.frac (2837413791525493427070731885828358339786183888310761985329139303803392241057337751254709655773699471) (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445) := rfl
  have hInt19 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76319870873399214112249 : Int) * (2837413791525493427070731885828358339786183888310761985329139303803392241057337751254709655773699471 : Int) * (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 : Int) = (216551054183627735669515419181963813988385878483917205714004479884709922726105231307656074361229525437338353994557785920279 : Int) * 3697016565326664955493881 * 8406555797678082021472528944976854061723486495726752430981031192423236074596728289915052497505746445 := rfl
  have hBridge23 : ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH1) = N3.frac (216551054183627735669515419181963813988385878483917205714004479884709922726105231307656074361229525437338353994557785920279) (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 + (216551054183627735669515419181963813988385878483917205714004479884709922726105231307656074361229525437338353994557785920279 : Int) * 1) * (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 : Int) = (31295727095542412681987478573147048350161583478728106256132640508213699559107660833535424746214829657764088096212528320923324 : Int) * 1 * 31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH1)) = N3.frac (31295727095542412681987478573147048350161583478728106256132640508213699559107660833535424746214829657764088096212528320923324) (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31295727095542412681987478573147048350161583478728106256132640508213699559107660833535424746214829657764088096212528320923324 : Int) * 31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 = (31295727095542412681987478573147048350161583478728106256132640508213699559107660833535424746214829657764088096212528320923324 : Int) * 31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082F02LogY ^ 2) * q11EdgeS002G018082F02LogH1)) = q11EdgeS002G018082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 0 5 q11EdgeS002G018082F02LogH1 q11EdgeS002G018082F02LogH0 q11EdgeS002G018082F02LogH1_exact hBridge32
theorem q11EdgeS002G018082F02LogP0_exact : (q11EdgeS002G018082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082F02LogP0 := by
  have hBridge1 : q11EdgeS002G018082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082F02LogP1_exact : (q11EdgeS002G018082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082F02LogP1 := by
  have hBridge1 : q11EdgeS002G018082F02LogP1 = N3.frac (76319870873399214112249) (3697016565326664955493881) := rfl
  have hBridge2 : q11EdgeS002G018082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt4 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge8 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge10 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76319870873399214112249 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1 * 3697016565326664955493881 := rfl
  have hBridge15 : (q11EdgeS002G018082F02LogP0 * (q11EdgeS002G018082F02LogY ^ 2)) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76319870873399214112249 : Int) * 3697016565326664955493881 = (76319870873399214112249 : Int) * 3697016565326664955493881 := rfl
  have hBridge19 : (q11EdgeS002G018082F02LogP0 * (q11EdgeS002G018082F02LogY ^ 2)) = q11EdgeS002G018082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 0 q11EdgeS002G018082F02LogP0 q11EdgeS002G018082F02LogP1 q11EdgeS002G018082F02LogP0_exact hBridge19
theorem q11EdgeS002G018082F02LogP2_exact : (q11EdgeS002G018082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082F02LogP2 := by
  have hBridge1 : q11EdgeS002G018082F02LogP2 = N3.frac (5824722690132329721124205387154172757171838001) (13667931484299770728438441619425349254524628442161) := rfl
  have hBridge2 : q11EdgeS002G018082F02LogP1 = N3.frac (76319870873399214112249) (3697016565326664955493881) := rfl
  have hBridge3 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt4 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge8 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge10 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge9.trans hBridge8
  have hInt11 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13667931484299770728438441619425349254524628442161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76319870873399214112249 : Int) * (76319870873399214112249 : Int) * (13667931484299770728438441619425349254524628442161 : Int) = (5824722690132329721124205387154172757171838001 : Int) * 3697016565326664955493881 * 3697016565326664955493881 := rfl
  have hBridge15 : (q11EdgeS002G018082F02LogP1 * (q11EdgeS002G018082F02LogY ^ 2)) = N3.frac (5824722690132329721124205387154172757171838001) (13667931484299770728438441619425349254524628442161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13667931484299770728438441619425349254524628442161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13667931484299770728438441619425349254524628442161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5824722690132329721124205387154172757171838001 : Int) * 13667931484299770728438441619425349254524628442161 = (5824722690132329721124205387154172757171838001 : Int) * 13667931484299770728438441619425349254524628442161 := rfl
  have hBridge19 : (q11EdgeS002G018082F02LogP1 * (q11EdgeS002G018082F02LogY ^ 2)) = q11EdgeS002G018082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 1 q11EdgeS002G018082F02LogP1 q11EdgeS002G018082F02LogP2 q11EdgeS002G018082F02LogP1_exact hBridge19
theorem q11EdgeS002G018082F02LogP3_exact : (q11EdgeS002G018082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082F02LogP3 := by
  have hBridge1 : q11EdgeS002G018082F02LogP3 = N3.frac (444542083584257907096697240664290195166387357334144780828512857774249) (50530569111206124038751234730714057793899567376671343608589121187397916841) := rfl
  have hBridge2 : q11EdgeS002G018082F02LogP2 = N3.frac (5824722690132329721124205387154172757171838001) (13667931484299770728438441619425349254524628442161) := rfl
  have hBridge3 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt4 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge8 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge10 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge9.trans hBridge8
  have hInt11 : (13667931484299770728438441619425349254524628442161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50530569111206124038751234730714057793899567376671343608589121187397916841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5824722690132329721124205387154172757171838001 : Int) * (76319870873399214112249 : Int) * (50530569111206124038751234730714057793899567376671343608589121187397916841 : Int) = (444542083584257907096697240664290195166387357334144780828512857774249 : Int) * 13667931484299770728438441619425349254524628442161 * 3697016565326664955493881 := rfl
  have hBridge15 : (q11EdgeS002G018082F02LogP2 * (q11EdgeS002G018082F02LogY ^ 2)) = N3.frac (444542083584257907096697240664290195166387357334144780828512857774249) (50530569111206124038751234730714057793899567376671343608589121187397916841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50530569111206124038751234730714057793899567376671343608589121187397916841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50530569111206124038751234730714057793899567376671343608589121187397916841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (444542083584257907096697240664290195166387357334144780828512857774249 : Int) * 50530569111206124038751234730714057793899567376671343608589121187397916841 = (444542083584257907096697240664290195166387357334144780828512857774249 : Int) * 50530569111206124038751234730714057793899567376671343608589121187397916841 := rfl
  have hBridge19 : (q11EdgeS002G018082F02LogP2 * (q11EdgeS002G018082F02LogY ^ 2)) = q11EdgeS002G018082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 2 q11EdgeS002G018082F02LogP2 q11EdgeS002G018082F02LogP3 q11EdgeS002G018082F02LogP2_exact hBridge19
theorem q11EdgeS002G018082F02LogP4_exact : (q11EdgeS002G018082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082F02LogP4 := by
  have hBridge1 : q11EdgeS002G018082F02LogP4 = N3.frac (33927394416942403958404574008647099143230374374940703466421595009884989299772605812587676001) (186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921) := rfl
  have hBridge2 : q11EdgeS002G018082F02LogP3 = N3.frac (444542083584257907096697240664290195166387357334144780828512857774249) (50530569111206124038751234730714057793899567376671343608589121187397916841) := rfl
  have hBridge3 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt4 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge8 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge10 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge9.trans hBridge8
  have hInt11 : (50530569111206124038751234730714057793899567376671343608589121187397916841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (444542083584257907096697240664290195166387357334144780828512857774249 : Int) * (76319870873399214112249 : Int) * (186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921 : Int) = (33927394416942403958404574008647099143230374374940703466421595009884989299772605812587676001 : Int) * 50530569111206124038751234730714057793899567376671343608589121187397916841 * 3697016565326664955493881 := rfl
  have hBridge15 : (q11EdgeS002G018082F02LogP3 * (q11EdgeS002G018082F02LogY ^ 2)) = N3.frac (33927394416942403958404574008647099143230374374940703466421595009884989299772605812587676001) (186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33927394416942403958404574008647099143230374374940703466421595009884989299772605812587676001 : Int) * 186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921 = (33927394416942403958404574008647099143230374374940703466421595009884989299772605812587676001 : Int) * 186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921 := rfl
  have hBridge19 : (q11EdgeS002G018082F02LogP3 * (q11EdgeS002G018082F02LogY ^ 2)) = q11EdgeS002G018082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 3 q11EdgeS002G018082F02LogP3 q11EdgeS002G018082F02LogP4 q11EdgeS002G018082F02LogP3_exact hBridge19
theorem q11EdgeS002G018082F02LogP5_exact : (q11EdgeS002G018082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082F02LogP5 := by
  have hBridge1 : q11EdgeS002G018082F02LogP5 = N3.frac (2589334360971929688226722492193737017572614175320916377993263493739486595972265808262320255354522625217217257436249) (690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401) := rfl
  have hBridge2 : q11EdgeS002G018082F02LogP4 = N3.frac (33927394416942403958404574008647099143230374374940703466421595009884989299772605812587676001) (186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921) := rfl
  have hBridge3 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt4 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge8 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge10 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge9.trans hBridge8
  have hInt11 : (186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33927394416942403958404574008647099143230374374940703466421595009884989299772605812587676001 : Int) * (76319870873399214112249 : Int) * (690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401 : Int) = (2589334360971929688226722492193737017572614175320916377993263493739486595972265808262320255354522625217217257436249 : Int) * 186812351059512933810500643221707868038299699905038942910689582053849690546593961998112277722349921 * 3697016565326664955493881 := rfl
  have hBridge15 : (q11EdgeS002G018082F02LogP4 * (q11EdgeS002G018082F02LogY ^ 2)) = N3.frac (2589334360971929688226722492193737017572614175320916377993263493739486595972265808262320255354522625217217257436249) (690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2589334360971929688226722492193737017572614175320916377993263493739486595972265808262320255354522625217217257436249 : Int) * 690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401 = (2589334360971929688226722492193737017572614175320916377993263493739486595972265808262320255354522625217217257436249 : Int) * 690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401 := rfl
  have hBridge19 : (q11EdgeS002G018082F02LogP4 * (q11EdgeS002G018082F02LogY ^ 2)) = q11EdgeS002G018082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 4 q11EdgeS002G018082F02LogP4 q11EdgeS002G018082F02LogP5 q11EdgeS002G018082F02LogP4_exact hBridge19
theorem q11EdgeS002G018082F02LogP6_exact : (q11EdgeS002G018082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082F02LogP6 := by
  have hBridge1 : q11EdgeS002G018082F02LogP6 = N3.frac (197617664077433343401329849575524638047222049317529741385371661582584206111673197686501361433700052223193281402514999037692951638247514001) (2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281) := rfl
  have hBridge2 : q11EdgeS002G018082F02LogP5 = N3.frac (2589334360971929688226722492193737017572614175320916377993263493739486595972265808262320255354522625217217257436249) (690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401) := rfl
  have hBridge3 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hInt4 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge8 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge10 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge9.trans hBridge8
  have hInt11 : (690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2589334360971929688226722492193737017572614175320916377993263493739486595972265808262320255354522625217217257436249 : Int) * (76319870873399214112249 : Int) * (2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281 : Int) = (197617664077433343401329849575524638047222049317529741385371661582584206111673197686501361433700052223193281402514999037692951638247514001 : Int) * 690648356474639665473732514532557434137182168894315312231525245073977547475145680049505970485635558496149994271510456333401 * 3697016565326664955493881 := rfl
  have hBridge15 : (q11EdgeS002G018082F02LogP5 * (q11EdgeS002G018082F02LogY ^ 2)) = N3.frac (197617664077433343401329849575524638047222049317529741385371661582584206111673197686501361433700052223193281402514999037692951638247514001) (2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197617664077433343401329849575524638047222049317529741385371661582584206111673197686501361433700052223193281402514999037692951638247514001 : Int) * 2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281 = (197617664077433343401329849575524638047222049317529741385371661582584206111673197686501361433700052223193281402514999037692951638247514001 : Int) * 2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281 := rfl
  have hBridge19 : (q11EdgeS002G018082F02LogP5 * (q11EdgeS002G018082F02LogY ^ 2)) = q11EdgeS002G018082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02LogY ^ 2) 5 q11EdgeS002G018082F02LogP5 q11EdgeS002G018082F02LogP6 q11EdgeS002G018082F02LogP5_exact hBridge19
def q11EdgeS002G018082F02LogPositive : QI := ⟨((873115529667 : Rat) / 274877906944), ((54569720605 : Rat) / 17179869184)⟩
theorem q11EdgeS002G018082F02LogPositive_exact : logPos q11EdgeS002G018082F02LogArgument q11EdgeS002G018082F02LogK = q11EdgeS002G018082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082F02LogArgument q11EdgeS002G018082F02LogK q11EdgeS002G018082F02LogDown q11EdgeS002G018082F02LogUp q11EdgeS002G018082F02LogY q11EdgeS002G018082F02LogH0 q11EdgeS002G018082F02LogP6 q11EdgeS002G018082F02LogPositive
    q11EdgeS002G018082F02LogDown_exact q11EdgeS002G018082F02LogUp_exact q11EdgeS002G018082F02LogY_exact q11EdgeS002G018082F02LogH0_exact q11EdgeS002G018082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F02LogDown = N3.frac (823251115083) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082F02LogUp = N3.frac (205812778771) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G018082F02LogY = N3.frac (-276260512693) (1922762742859) := rfl
  have hBridge7 : q11EdgeS002G018082F02LogH0 = N3.frac (31295727095542412681987478573147048350161583478728106256132640508213699559107660833535424746214829657764088096212528320923324) (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045) := rfl
  have hBridge8 : q11EdgeS002G018082F02LogP6 = N3.frac (197617664077433343401329849575524638047222049317529741385371661582584206111673197686501361433700052223193281402514999037692951638247514001) (2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (823251115083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823251115082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922762742859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922762742858 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-276260512693 : Int) * 1 < (0 : Int) * 1922762742859 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276260512692 rfl
  have hBridge16 : q11EdgeS002G018082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082F02LogY) = N3.frac (276260512693) (1922762742859) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276260512693) (1922762742859))
  have hInt18 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-276260512693 : Int) * (31295727095542412681987478573147048350161583478728106256132640508213699559107660833535424746214829657764088096212528320923324 : Int) * (59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655 : Int) = (-8645773612514758722452045996823955679695298841226145093868184042210976717805350439456452168166828252373568705503291385428059927381751532 : Int) * 1922762742859 * 31079176041358784946317963153965084536173197600244189050418636028328989636381555602227768671853600132326749742217970535003045 := rfl
  have hBridge22 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0) = N3.frac (-8645773612514758722452045996823955679695298841226145093868184042210976717805350439456452168166828252373568705503291385428059927381751532) (59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8645773612514758722452045996823955679695298841226145093868184042210976717805350439456452168166828252373568705503291385428059927381751532 : Int) * (59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655 : Int) = (-17291547225029517444904091993647911359390597682452290187736368084421953435610700878912904336333656504747137411006582770856119854763503064 : Int) * 1 * 59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0)) = N3.frac (-17291547225029517444904091993647911359390597682452290187736368084421953435610700878912904336333656504747137411006582770856119854763503064) (59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4909463973700396020462430750969760289693916527310711211626745297431418380061627655174279855236643264233362129896452000664961160981118153406940860051843097664379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276260512693 : Int) * (197617664077433343401329849575524638047222049317529741385371661582584206111673197686501361433700052223193281402514999037692951638247514001 : Int) * (4909463973700396020462430750969760289693916527310711211626745297431418380061627655174279855236643264233362129896452000664961160981118153406940860051843097664379 : Int) = (54593957195224784299584512701739004931378817688874897107398475319158004540255221604939607595116473955160250385891815733775456451494712485948955714693 : Int) * 1922762742859 * 2553338414702378460292157904513211463984706169092103518810865524235795127937360271710573525268184443542744543618390145452882936108552758346351419281 := rfl
  have hBridge32 : ((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) = N3.frac (54593957195224784299584512701739004931378817688874897107398475319158004540255221604939607595116473955160250385891815733775456451494712485948955714693) (4909463973700396020462430750969760289693916527310711211626745297431418380061627655174279855236643264233362129896452000664961160981118153406940860051843097664379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922762742859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-276260512693 : Int) * (-276260512693 : Int) * (3697016565326664955493881 : Int) = (76319870873399214112249 : Int) * 1922762742859 * 1922762742859 := rfl
  have hBridge37 : (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) = N3.frac (76319870873399214112249) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082F02LogY ^ 2) = (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogY) := pow_two q11EdgeS002G018082F02LogY
  have hBridge39 : (q11EdgeS002G018082F02LogY ^ 2) = N3.frac (76319870873399214112249) (3697016565326664955493881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3697016565326664955493881 - (76319870873399214112249 : Int) * 1) * (3697016565326664955493881 : Int) = (3620696694453265741381632 : Int) * 1 * 3697016565326664955493881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2)) = N3.frac (3620696694453265741381632) (3697016565326664955493881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4909463973700396020462430750969760289693916527310711211626745297431418380061627655174279855236643264233362129896452000664961160981118153406940860051843097664379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3697016565326664955493881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4808114777690690722058206795591951882743130389638444408337229394651392874224666178311197696392104928043036796423891765534486557634316005938246688147238276825088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3620696694453265741381632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (54593957195224784299584512701739004931378817688874897107398475319158004540255221604939607595116473955160250385891815733775456451494712485948955714693 : Int) * 3697016565326664955493881 * (4808114777690690722058206795591951882743130389638444408337229394651392874224666178311197696392104928043036796423891765534486557634316005938246688147238276825088 : Int) = (54593957195224784299584512701739004931378817688874897107398475319158004540255221604939607595116473955160250385891815733775456451494712485948955714693 : Int) * 4909463973700396020462430750969760289693916527310711211626745297431418380061627655174279855236643264233362129896452000664961160981118153406940860051843097664379 * (3620696694453265741381632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2))) = N3.frac (54593957195224784299584512701739004931378817688874897107398475319158004540255221604939607595116473955160250385891815733775456451494712485948955714693) (4808114777690690722058206795591951882743130389638444408337229394651392874224666178311197696392104928043036796423891765534486557634316005938246688147238276825088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4808114777690690722058206795591951882743130389638444408337229394651392874224666178311197696392104928043036796423891765534486557634316005938246688147238276825088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2404057388845345361029103397795975941371565194819222204168614697325696437112333089155598848196052464021518398211945882767243278817158002969123344073619138412544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (54593957195224784299584512701739004931378817688874897107398475319158004540255221604939607595116473955160250385891815733775456451494712485948955714693 : Int) * (2404057388845345361029103397795975941371565194819222204168614697325696437112333089155598848196052464021518398211945882767243278817158002969123344073619138412544 : Int) = (54593957195224784299584512701739004931378817688874897107398475319158004540255221604939607595116473955160250385891815733775456451494712485948955714693 : Int) * 1 * 4808114777690690722058206795591951882743130389638444408337229394651392874224666178311197696392104928043036796423891765534486557634316005938246688147238276825088 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2)))) = N3.frac (54593957195224784299584512701739004931378817688874897107398475319158004540255221604939607595116473955160250385891815733775456451494712485948955714693) (2404057388845345361029103397795975941371565194819222204168614697325696437112333089155598848196052464021518398211945882767243278817158002969123344073619138412544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G018082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G018082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G018082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G018082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((205812778771 : Int) * 1099511627776 - (823251115083 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G018082F02LogUp - q11EdgeS002G018082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823251115083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (823251115083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (823251115083 : Int) = (1 : Int) * 1099511627776 * (823251115083 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082F02LogUp - q11EdgeS002G018082F02LogDown) / q11EdgeS002G018082F02LogDown) = N3.frac (1) (823251115083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2404057388845345361029103397795975941371565194819222204168614697325696437112333089155598848196052464021518398211945882767243278817158002969123344073619138412544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17291547225029517444904091993647911359390597682452290187736368084421953435610700878912904336333656504747137411006582770856119854763503064 : Int) * 2404057388845345361029103397795975941371565194819222204168614697325696437112333089155598848196052464021518398211945882767243278817158002969123344073619138412544 - (54593957195224784299584512701739004931378817688874897107398475319158004540255221604939607595116473955160250385891815733775456451494712485948955714693 : Int) * 59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655) * (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 : Int) = (-10434574647426728330889718222925802089178953266416583127056836765056754814237049976229919340649148454586952655417840540142459327299493890446624811368040273273803 : Int) * 59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655 * 2404057388845345361029103397795975941371565194819222204168614697325696437112333089155598848196052464021518398211945882767243278817158002969123344073619138412544 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2))))) = N3.frac (-10434574647426728330889718222925802089178953266416583127056836765056754814237049976229919340649148454586952655417840540142459327299493890446624811368040273273803) (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10434574647426728330889718222925802089178953266416583127056836765056754814237049976229919340649148454586952655417840540142459327299493890446624811368040273273803 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160) * (687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000 : Int) = (2184731396222256003138695718307526283561868888499730534502132836698877811429392697605666396937874485233032671276546244693430053129916381048076079282305512622224233500497198497 : Int) * 36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2))))) + ((q11EdgeS002G018082F02LogK : Rat) * L2.lo)) = N3.frac (2184731396222256003138695718307526283561868888499730534502132836698877811429392697605666396937874485233032671276546244693430053129916381048076079282305512622224233500497198497) (687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2404057388845345361029103397795975941371565194819222204168614697325696437112333089155598848196052464021518398211945882767243278817158002969123344073619138412544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17291547225029517444904091993647911359390597682452290187736368084421953435610700878912904336333656504747137411006582770856119854763503064 : Int) * 2404057388845345361029103397795975941371565194819222204168614697325696437112333089155598848196052464021518398211945882767243278817158002969123344073619138412544 + (54593957195224784299584512701739004931378817688874897107398475319158004540255221604939607595116473955160250385891815733775456451494712485948955714693 : Int) * 59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655) * (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 : Int) = (-10434574645788909615032974693938266708126783118475218596390589851834800554662309840022262692500960226733458436763033028565704855286230196901783436789571601833013 : Int) * 59757881771080734968697845906660004464290183221326113546759071252039446139673184905616682062348579702126386687963496216122898472117005655 * 2404057388845345361029103397795975941371565194819222204168614697325696437112333089155598848196052464021518398211945882767243278817158002969123344073619138412544 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2))))) = N3.frac (-10434574645788909615032974693938266708126783118475218596390589851834800554662309840022262692500960226733458436763033028565704855286230196901783436789571601833013) (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823251115083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10434574645788909615032974693938266708126783118475218596390589851834800554662309840022262692500960226733458436763033028565704855286230196901783436789571601833013 : Int) * 823251115083 + (1 : Int) * 36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160) * (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 : Int) = (-10434574645745106624460596869466168432820158745096600512245191479579378640581227268165733663842138339387143005036495257475195547878858660371953735298598237117493 : Int) * 36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 * 823251115083 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2))))) + ((q11EdgeS002G018082F02LogUp - q11EdgeS002G018082F02LogDown) / q11EdgeS002G018082F02LogDown)) = N3.frac (-10434574645745106624460596869466168432820158745096600512245191479579378640581227268165733663842138339387143005036495257475195547878858660371953735298598237117493) (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10434574645745106624460596869466168432820158745096600512245191479579378640581227268165733663842138339387143005036495257475195547878858660371953735298598237117493 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160) * (687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000 : Int) = (2184731396254330391768788828537457820397271897459590016512297339321268898751026395313102251078927400746767098995587100434337296082006285285484036778581011706296236880424288863 : Int) * 36060860832680180415436550966939639120573477922288333062529220459885446556684996337333982722940786960322775973179188241508649182257370044536850161104287076188160 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2))))) + ((q11EdgeS002G018082F02LogUp - q11EdgeS002G018082F02LogDown) / q11EdgeS002G018082F02LogDown)) + ((q11EdgeS002G018082F02LogK : Rat) * L2.hi)) = N3.frac (2184731396254330391768788828537457820397271897459590016512297339321268898751026395313102251078927400746767098995587100434337296082006285285484036778581011706296236880424288863) (687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3492462118668 : Int) * 687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000 ≤ (2184731396222256003138695718307526283561868888499730534502132836698877811429392697605666396937874485233032671276546244693430053129916381048076079282305512622224233500497198497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475425386874507436319371471941775290553654099167679569568614242203033304311819832640237832504665863061487236024609008255740193917423205830459745667695632205585224764250652672 rfl
  have hInt115 : (2184731396222256003138695718307526283561868888499730534502132836698877811429392697605666396937874485233032671276546244693430053129916381048076079282305512622224233500497198497 : Int) * 1099511627776 < ((3492462118668 : Int)+1) * 687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212380949198036288035115965629552665084725530392568482313733254971905785590771802822217587473300196820157508336871480359460786884299703039032788227878690994414775235749347327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2))))) + ((q11EdgeS002G018082F02LogK : Rat) * L2.lo))) = N3.frac (3492462118668) 1099511627776 := root129_rdn_cert (3492462118668 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3492462118720 : Int)-1) * 687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000 < (2184731396254330391768788828537457820397271897459590016512297339321268898751026395313102251078927400746767098995587100434337296082006285285484036778581011706296236880424288863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663465499768479861595133858735315719419704700819189779447536972565162745196361829789012856685140715032031358722021298161164362197938151191635972268210659658594117284358258687 rfl
  have hInt119 : (2184731396254330391768788828537457820397271897459590016512297339321268898751026395313102251078927400746767098995587100434337296082006285285484036778581011706296236880424288863 : Int) * 1099511627776 ≤ (3492462118720 : Int) * 687806336072543724354487437571327955638379629560248051882347497174939089902591635462455419977966059881644744361480488615200980801722908869492533895574323200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24340836304063862759353578836012236218674928741058272434810524609776344706229805673442563292825344849613385639459190454036618603784757677856561627363663541405882715641741312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2))))) + ((q11EdgeS002G018082F02LogUp - q11EdgeS002G018082F02LogDown) / q11EdgeS002G018082F02LogDown)) + ((q11EdgeS002G018082F02LogK : Rat) * L2.hi))) = N3.frac (3492462118720) 1099511627776 := root129_rup_cert (3492462118720 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082F02LogPositive.lo = N3.frac (873115529667) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G018082F02LogPositive.hi = N3.frac (54569720605) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3492462118668 : Int) * 274877906944 = (873115529667 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2))))) + ((q11EdgeS002G018082F02LogK : Rat) * L2.lo))) = q11EdgeS002G018082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3492462118720 : Int) * 17179869184 = (54569720605 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082F02LogY * q11EdgeS002G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F02LogY) * q11EdgeS002G018082F02LogP6) / ((1 : Rat) - (q11EdgeS002G018082F02LogY ^ 2))))) + ((q11EdgeS002G018082F02LogUp - q11EdgeS002G018082F02LogDown) / q11EdgeS002G018082F02LogDown)) + ((q11EdgeS002G018082F02LogK : Rat) * L2.hi))) = q11EdgeS002G018082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082F02LogValue : QI := ⟨((873115529667 : Rat) / 274877906944), ((54569720605 : Rat) / 17179869184)⟩
theorem q11EdgeS002G018082F02LogValue_exact : logI q11EdgeS002G018082F02LogArgument = q11EdgeS002G018082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082F02LogArgument q11EdgeS002G018082F02LogK q11EdgeS002G018082F02LogPositive q11EdgeS002G018082F02LogValue q11EdgeS002G018082F02LogK_exact q11EdgeS002G018082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F02LogArgument = N3.frac (147919287991626272153699288254210473170041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (147919287991626272153699288254210473170041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147919287991626272153699288254210473170040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082F02LogPositive.lo = N3.frac (873115529667) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G018082F02LogPositive.hi = N3.frac (54569720605) (17179869184) := rfl
  have hBridge11 : q11EdgeS002G018082F02LogValue.lo = N3.frac (873115529667) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G018082F02LogValue.hi = N3.frac (54569720605) (17179869184) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (873115529667 : Int) * 274877906944 = (873115529667 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G018082F02LogPositive.lo = q11EdgeS002G018082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54569720605 : Int) * 17179869184 = (54569720605 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS002G018082F02LogPositive.hi = q11EdgeS002G018082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082F02AtanMagnitude : Rat := ((384364287390652088821 : Rat) / 13541882081250000000)
def q11EdgeS002G018082F02AtanReduced : Rat := ((13541882081250000000 : Rat) / 384364287390652088821)
def q11EdgeS002G018082F02AtanRatio : Rat := ((13541882081250000000 : Rat) / 384364287390652088821)
def q11EdgeS002G018082F02AtanDown : Rat := ((19368938919 : Rat) / 549755813888)
def q11EdgeS002G018082F02AtanUp : Rat := ((38737877839 : Rat) / 1099511627776)
def q11EdgeS002G018082F02AtanIndex : Nat := 0
theorem q11EdgeS002G018082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082F02AtanArgument = q11EdgeS002G018082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082F02AtanArgument = N3.frac (384364287390652088821) (13541882081250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (0 : Int) * 13541882081250000000 ≤ (384364287390652088821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384364287390652088821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082F02AtanMagnitude = N3.frac (384364287390652088821) (13541882081250000000) := rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384364287390652088821 : Int) * 13541882081250000000 = (384364287390652088821 : Int) * 13541882081250000000 := rfl
  have hBridge11 : q11EdgeS002G018082F02AtanArgument = q11EdgeS002G018082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082F02AtanMagnitude = q11EdgeS002G018082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G018082F02AtanMagnitude = N3.frac (384364287390652088821) (13541882081250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (1 : Int) * 13541882081250000000 < (384364287390652088821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370822405309402088820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13541882081250000000 * (384364287390652088821 : Int) = (13541882081250000000 : Int) * 1 * (384364287390652088821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082F02AtanMagnitude) = N3.frac (13541882081250000000) (384364287390652088821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082F02AtanReduced = N3.frac (13541882081250000000) (384364287390652088821) := rfl
  have hInt14 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13541882081250000000 : Int) * 384364287390652088821 = (13541882081250000000 : Int) * 384364287390652088821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082F02AtanMagnitude) = q11EdgeS002G018082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082F02AtanIndex_exact : atIdx q11EdgeS002G018082F02AtanReduced = q11EdgeS002G018082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G018082F02AtanReduced = N3.frac (13541882081250000000) (384364287390652088821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (384364287390652088821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384364287390652088820 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13541882081250000000 : Int) * 8 < (1 : Int) * 384364287390652088821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276029230740652088820 rfl
  have hBridge13 : q11EdgeS002G018082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082F02AtanIndex]
theorem q11EdgeS002G018082F02AtanRatio_exact : (q11EdgeS002G018082F02AtanReduced - (q11EdgeS002G018082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082F02AtanReduced * ((q11EdgeS002G018082F02AtanIndex : Rat) / 4)) = q11EdgeS002G018082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G018082F02AtanReduced = N3.frac (13541882081250000000) (384364287390652088821) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13541882081250000000 : Int) * 1 - (0 : Int) * 384364287390652088821) * (384364287390652088821 : Int) = (13541882081250000000 : Int) * 384364287390652088821 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082F02AtanReduced - ((q11EdgeS002G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (13541882081250000000) (384364287390652088821) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13541882081250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 384364287390652088821 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082F02AtanReduced * ((q11EdgeS002G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082F02AtanReduced * ((q11EdgeS002G018082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13541882081250000000 : Int) * 1 * (384364287390652088821 : Int) = (13541882081250000000 : Int) * 384364287390652088821 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082F02AtanReduced - ((q11EdgeS002G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082F02AtanReduced * ((q11EdgeS002G018082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13541882081250000000) (384364287390652088821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082F02AtanRatio = N3.frac (13541882081250000000) (384364287390652088821) := rfl
  have hInt35 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (384364287390652088821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13541882081250000000 : Int) * 384364287390652088821 = (13541882081250000000 : Int) * 384364287390652088821 := rfl
  have hBridge38 : ((q11EdgeS002G018082F02AtanReduced - ((q11EdgeS002G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082F02AtanReduced * ((q11EdgeS002G018082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082F02AtanDown_exact : rdn q11EdgeS002G018082F02AtanRatio = q11EdgeS002G018082F02AtanDown := by
  have hBridge1 : q11EdgeS002G018082F02AtanRatio = N3.frac (13541882081250000000) (384364287390652088821) := rfl
  have hInt2 : 0 < (384364287390652088821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38737877838 : Int) * 384364287390652088821 ≤ (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76829788892576551002 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 < ((38737877838 : Int)+1) * 384364287390652088821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307534498498075537818 rfl
  have hBridge5 : (rdn q11EdgeS002G018082F02AtanRatio) = N3.frac (38737877838) 1099511627776 := root129_rdn_cert (38737877838 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38737877838 : Int) * 549755813888 = (19368938919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082F02AtanRatio) = q11EdgeS002G018082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082F02AtanUp_exact : rup q11EdgeS002G018082F02AtanRatio = q11EdgeS002G018082F02AtanUp := by
  have hBridge1 : q11EdgeS002G018082F02AtanRatio = N3.frac (13541882081250000000) (384364287390652088821) := rfl
  have hInt2 : 0 < (384364287390652088821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38737877839 : Int)-1) * 384364287390652088821 < (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76829788892576551001 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 ≤ (38737877839 : Int) * 384364287390652088821 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307534498498075537819 rfl
  have hBridge5 : (rup q11EdgeS002G018082F02AtanRatio) = N3.frac (38737877839) 1099511627776 := root129_rup_cert (38737877839 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082F02AtanUp = N3.frac (38737877839) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38737877839 : Int) * 1099511627776 = (38737877839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082F02AtanRatio) = q11EdgeS002G018082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082F02AtanH0 : Rat := ((88224002203784774640076072552199606540445915734742349494740013054542035769769206484512590807135689124035358767436041863 : Rat) / (35 * 2 ^ 390))
def q11EdgeS002G018082F02AtanH1 : Rat := ((291812174888423580292685906318100529495149178467860207093227903071364355158506565638029485094171 : Rat) / (105 * 2 ^ 312))
def q11EdgeS002G018082F02AtanH2 : Rat := ((193077722084692631530203043684760811635276205739823002691628977476692583 : Rat) / (35 * 2 ^ 234))
def q11EdgeS002G018082F02AtanH3 : Rat := ((91255754432651313456841161887376030348621428181 : Rat) / (7 * 2 ^ 156))
def q11EdgeS002G018082F02AtanH4 : Rat := ((301924509253327150404085 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G018082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082F02AtanP1 : Rat := ((375155794847952888561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G018082F02AtanP2 : Rat := ((140741870407999315084415046086943684650721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G018082F02AtanP3 : Rat := ((52800128261300562555890850467033268930860686775189550321302481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G018082F02AtanP4 : Rat := ((19808274085942073293863003994177060490324348344541190798189418596976018415765819841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G018082F02AtanP5 : Rat := ((7431188809277705973147953603112976535908779087583494170143926289718254895856234975804666751108275738801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G018082F02AtanP6 : Rat := ((2787853544409790367124072109401460344017883745419446065209969652335771854225794735991945221032950681667083423782384296755361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G018082F02AtanH6_exact : hsum (-q11EdgeS002G018082F02AtanDown ^ 2) 6 0 = q11EdgeS002G018082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge8 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (-375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082F02AtanH5_exact : hsum (-q11EdgeS002G018082F02AtanDown ^ 2) 5 1 = q11EdgeS002G018082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge8 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (-375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-375155794847952888561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH6)) = q11EdgeS002G018082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F02AtanDown ^ 2) 5 0 q11EdgeS002G018082F02AtanH6 q11EdgeS002G018082F02AtanH5 q11EdgeS002G018082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8cf0c3212725710f : q11EdgeS002G018082F02AtanH4 = N3.frac (301924509253327150404085) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanH4_exact : hsum (-q11EdgeS002G018082F02AtanDown ^ 2) 4 2 = q11EdgeS002G018082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge8 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (-375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F02AtanH4 = N3.frac (301924509253327150404085) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8cf0c3212725710f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-375155794847952888561 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-34105072258904808051 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH5) = N3.frac (-34105072258904808051) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-34105072258904808051 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301924509253327150404085 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH5)) = N3.frac (301924509253327150404085) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301924509253327150404085 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301924509253327150404085 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH5)) = q11EdgeS002G018082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F02AtanDown ^ 2) 4 1 q11EdgeS002G018082F02AtanH5 q11EdgeS002G018082F02AtanH4 q11EdgeS002G018082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_de66f2f31a234641 : q11EdgeS002G018082F02AtanH3 = N3.frac (91255754432651313456841161887376030348621428181) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanH3_exact : hsum (-q11EdgeS002G018082F02AtanDown ^ 2) 3 3 = q11EdgeS002G018082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge8 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (-375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F02AtanH3 = N3.frac (91255754432651313456841161887376030348621428181) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de66f2f31a234641
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F02AtanH4 = N3.frac (301924509253327150404085) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8cf0c3212725710f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-375155794847952888561 : Int) * (301924509253327150404085 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-12585414361445561555591451055951197124907965 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH4) = N3.frac (-12585414361445561555591451055951197124907965) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-12585414361445561555591451055951197124907965 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91255754432651313456841161887376030348621428181 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH4)) = N3.frac (91255754432651313456841161887376030348621428181) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91255754432651313456841161887376030348621428181 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91255754432651313456841161887376030348621428181 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH4)) = q11EdgeS002G018082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F02AtanDown ^ 2) 3 2 q11EdgeS002G018082F02AtanH4 q11EdgeS002G018082F02AtanH3 q11EdgeS002G018082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_86acc908b92a7140 : q11EdgeS002G018082F02AtanH2 = N3.frac (193077722084692631530203043684760811635276205739823002691628977476692583) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanH2_exact : hsum (-q11EdgeS002G018082F02AtanDown ^ 2) 2 4 = q11EdgeS002G018082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge8 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (-375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F02AtanH2 = N3.frac (193077722084692631530203043684760811635276205739823002691628977476692583) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86acc908b92a7140
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F02AtanH3 = N3.frac (91255754432651313456841161887376030348621428181) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de66f2f31a234641
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-375155794847952888561 : Int) * (91255754432651313456841161887376030348621428181 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-34235125088630903594024091799180206670969096189564170584340157937541 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH3) = N3.frac (-34235125088630903594024091799180206670969096189564170584340157937541) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-34235125088630903594024091799180206670969096189564170584340157937541 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193077722084692631530203043684760811635276205739823002691628977476692583 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH3)) = N3.frac (193077722084692631530203043684760811635276205739823002691628977476692583) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (193077722084692631530203043684760811635276205739823002691628977476692583 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193077722084692631530203043684760811635276205739823002691628977476692583 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH3)) = q11EdgeS002G018082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F02AtanDown ^ 2) 2 3 q11EdgeS002G018082F02AtanH3 q11EdgeS002G018082F02AtanH2 q11EdgeS002G018082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3210b890eda2ba05 : q11EdgeS002G018082F02AtanH1 = N3.frac (291812174888423580292685906318100529495149178467860207093227903071364355158506565638029485094171) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanH1_exact : hsum (-q11EdgeS002G018082F02AtanDown ^ 2) 1 5 = q11EdgeS002G018082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge8 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (-375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F02AtanH1 = N3.frac (291812174888423580292685906318100529495149178467860207093227903071364355158506565638029485094171) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3210b890eda2ba05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F02AtanH2 = N3.frac (193077722084692631530203043684760811635276205739823002691628977476692583) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86acc908b92a7140
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-375155794847952888561 : Int) * (193077722084692631530203043684760811635276205739823002691628977476692583 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-72434226296115011586155857422641224396443482696137932656397249359915991855128186807454243063 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH2) = N3.frac (-72434226296115011586155857422641224396443482696137932656397249359915991855128186807454243063) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-72434226296115011586155857422641224396443482696137932656397249359915991855128186807454243063 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291812174888423580292685906318100529495149178467860207093227903071364355158506565638029485094171 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH2)) = N3.frac (291812174888423580292685906318100529495149178467860207093227903071364355158506565638029485094171) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291812174888423580292685906318100529495149178467860207093227903071364355158506565638029485094171 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291812174888423580292685906318100529495149178467860207093227903071364355158506565638029485094171 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH2)) = q11EdgeS002G018082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F02AtanDown ^ 2) 1 4 q11EdgeS002G018082F02AtanH2 q11EdgeS002G018082F02AtanH1 q11EdgeS002G018082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee7da04fc187b608 : q11EdgeS002G018082F02AtanH0 = N3.frac (88224002203784774640076072552199606540445915734742349494740013054542035769769206484512590807135689124035358767436041863) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanH0_exact : hsum (-q11EdgeS002G018082F02AtanDown ^ 2) 0 6 = q11EdgeS002G018082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge8 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (-375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F02AtanH0 = N3.frac (88224002203784774640076072552199606540445915734742349494740013054542035769769206484512590807135689124035358767436041863) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ee7da04fc187b608
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F02AtanH1 = N3.frac (291812174888423580292685906318100529495149178467860207093227903071364355158506565638029485094171) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3210b890eda2ba05
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-375155794847952888561 : Int) * (291812174888423580292685906318100529495149178467860207093227903071364355158506565638029485094171 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-36491676138858795428977272122088382932700231100251041464164170968380998384545285055365603806521911371487930851225977 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH1) = N3.frac (-36491676138858795428977272122088382932700231100251041464164170968380998384545285055365603806521911371487930851225977) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-36491676138858795428977272122088382932700231100251041464164170968380998384545285055365603806521911371487930851225977 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88224002203784774640076072552199606540445915734742349494740013054542035769769206484512590807135689124035358767436041863 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH1)) = N3.frac (88224002203784774640076072552199606540445915734742349494740013054542035769769206484512590807135689124035358767436041863) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88224002203784774640076072552199606540445915734742349494740013054542035769769206484512590807135689124035358767436041863 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88224002203784774640076072552199606540445915734742349494740013054542035769769206484512590807135689124035358767436041863 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082F02AtanDown ^ 2)) * q11EdgeS002G018082F02AtanH1)) = q11EdgeS002G018082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F02AtanDown ^ 2) 0 5 q11EdgeS002G018082F02AtanH1 q11EdgeS002G018082F02AtanH0 q11EdgeS002G018082F02AtanH1_exact hBridge33
theorem q11EdgeS002G018082F02AtanP0_exact : (q11EdgeS002G018082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G018082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_857fe52cd1503fb6 : q11EdgeS002G018082F02AtanP1 = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanP1_exact : (q11EdgeS002G018082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G018082F02AtanP1 = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_857fe52cd1503fb6
  have hBridge2 : q11EdgeS002G018082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge10 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (375155794847952888561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F02AtanP0 * (q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (375155794847952888561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (375155794847952888561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F02AtanP0 * (q11EdgeS002G018082F02AtanDown ^ 2)) = q11EdgeS002G018082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02AtanDown ^ 2) 0 q11EdgeS002G018082F02AtanP0 q11EdgeS002G018082F02AtanP1 q11EdgeS002G018082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2dd2b31ed4b0d70d : q11EdgeS002G018082F02AtanP2 = N3.frac (140741870407999315084415046086943684650721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanP2_exact : (q11EdgeS002G018082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G018082F02AtanP2 = N3.frac (140741870407999315084415046086943684650721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2dd2b31ed4b0d70d
  have hBridge2 : q11EdgeS002G018082F02AtanP1 = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_857fe52cd1503fb6
  have hBridge3 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge10 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (375155794847952888561 : Int) * (375155794847952888561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (140741870407999315084415046086943684650721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F02AtanP1 * (q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (140741870407999315084415046086943684650721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140741870407999315084415046086943684650721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (140741870407999315084415046086943684650721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F02AtanP1 * (q11EdgeS002G018082F02AtanDown ^ 2)) = q11EdgeS002G018082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02AtanDown ^ 2) 1 q11EdgeS002G018082F02AtanP1 q11EdgeS002G018082F02AtanP2 q11EdgeS002G018082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2cd504545fa7d53b : q11EdgeS002G018082F02AtanP3 = N3.frac (52800128261300562555890850467033268930860686775189550321302481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanP3_exact : (q11EdgeS002G018082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G018082F02AtanP3 = N3.frac (52800128261300562555890850467033268930860686775189550321302481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2cd504545fa7d53b
  have hBridge2 : q11EdgeS002G018082F02AtanP2 = N3.frac (140741870407999315084415046086943684650721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2dd2b31ed4b0d70d
  have hBridge3 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge10 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140741870407999315084415046086943684650721 : Int) * (375155794847952888561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (52800128261300562555890850467033268930860686775189550321302481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F02AtanP2 * (q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (52800128261300562555890850467033268930860686775189550321302481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52800128261300562555890850467033268930860686775189550321302481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (52800128261300562555890850467033268930860686775189550321302481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F02AtanP2 * (q11EdgeS002G018082F02AtanDown ^ 2)) = q11EdgeS002G018082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02AtanDown ^ 2) 2 q11EdgeS002G018082F02AtanP2 q11EdgeS002G018082F02AtanP3 q11EdgeS002G018082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2878d359872f0693 : q11EdgeS002G018082F02AtanP4 = N3.frac (19808274085942073293863003994177060490324348344541190798189418596976018415765819841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanP4_exact : (q11EdgeS002G018082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G018082F02AtanP4 = N3.frac (19808274085942073293863003994177060490324348344541190798189418596976018415765819841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2878d359872f0693
  have hBridge2 : q11EdgeS002G018082F02AtanP3 = N3.frac (52800128261300562555890850467033268930860686775189550321302481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2cd504545fa7d53b
  have hBridge3 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge10 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52800128261300562555890850467033268930860686775189550321302481 : Int) * (375155794847952888561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (19808274085942073293863003994177060490324348344541190798189418596976018415765819841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F02AtanP3 * (q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (19808274085942073293863003994177060490324348344541190798189418596976018415765819841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19808274085942073293863003994177060490324348344541190798189418596976018415765819841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (19808274085942073293863003994177060490324348344541190798189418596976018415765819841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F02AtanP3 * (q11EdgeS002G018082F02AtanDown ^ 2)) = q11EdgeS002G018082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02AtanDown ^ 2) 3 q11EdgeS002G018082F02AtanP3 q11EdgeS002G018082F02AtanP4 q11EdgeS002G018082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7b6533f52bfee354 : q11EdgeS002G018082F02AtanP5 = N3.frac (7431188809277705973147953603112976535908779087583494170143926289718254895856234975804666751108275738801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanP5_exact : (q11EdgeS002G018082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G018082F02AtanP5 = N3.frac (7431188809277705973147953603112976535908779087583494170143926289718254895856234975804666751108275738801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7b6533f52bfee354
  have hBridge2 : q11EdgeS002G018082F02AtanP4 = N3.frac (19808274085942073293863003994177060490324348344541190798189418596976018415765819841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2878d359872f0693
  have hBridge3 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge10 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19808274085942073293863003994177060490324348344541190798189418596976018415765819841 : Int) * (375155794847952888561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7431188809277705973147953603112976535908779087583494170143926289718254895856234975804666751108275738801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F02AtanP4 * (q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (7431188809277705973147953603112976535908779087583494170143926289718254895856234975804666751108275738801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7431188809277705973147953603112976535908779087583494170143926289718254895856234975804666751108275738801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7431188809277705973147953603112976535908779087583494170143926289718254895856234975804666751108275738801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F02AtanP4 * (q11EdgeS002G018082F02AtanDown ^ 2)) = q11EdgeS002G018082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02AtanDown ^ 2) 4 q11EdgeS002G018082F02AtanP4 q11EdgeS002G018082F02AtanP5 q11EdgeS002G018082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3075955abf09a234 : q11EdgeS002G018082F02AtanP6 = N3.frac (2787853544409790367124072109401460344017883745419446065209969652335771854225794735991945221032950681667083423782384296755361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanP6_exact : (q11EdgeS002G018082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G018082F02AtanP6 = N3.frac (2787853544409790367124072109401460344017883745419446065209969652335771854225794735991945221032950681667083423782384296755361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3075955abf09a234
  have hBridge2 : q11EdgeS002G018082F02AtanP5 = N3.frac (7431188809277705973147953603112976535908779087583494170143926289718254895856234975804666751108275738801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7b6533f52bfee354
  have hBridge3 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19368938919 : Int) * (19368938919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (375155794847952888561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F02AtanDown ^ 2) = (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanDown) := pow_two q11EdgeS002G018082F02AtanDown
  have hBridge10 : (q11EdgeS002G018082F02AtanDown ^ 2) = N3.frac (375155794847952888561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7431188809277705973147953603112976535908779087583494170143926289718254895856234975804666751108275738801 : Int) * (375155794847952888561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2787853544409790367124072109401460344017883745419446065209969652335771854225794735991945221032950681667083423782384296755361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F02AtanP5 * (q11EdgeS002G018082F02AtanDown ^ 2)) = N3.frac (2787853544409790367124072109401460344017883745419446065209969652335771854225794735991945221032950681667083423782384296755361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2787853544409790367124072109401460344017883745419446065209969652335771854225794735991945221032950681667083423782384296755361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2787853544409790367124072109401460344017883745419446065209969652335771854225794735991945221032950681667083423782384296755361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F02AtanP5 * (q11EdgeS002G018082F02AtanDown ^ 2)) = q11EdgeS002G018082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F02AtanDown ^ 2) 5 q11EdgeS002G018082F02AtanP5 q11EdgeS002G018082F02AtanP6 q11EdgeS002G018082F02AtanP5_exact hBridge19
def q11EdgeS002G018082F02AtanSeries : QI := ⟨((6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419 : Rat) / (455 * 2 ^ 507)), ((6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G018082F02AtanShifted : QI := ⟨((6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419 : Rat) / (455 * 2 ^ 507)), ((6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G018082F02AtanPositive : QI := ⟨((5583691875240228487836080405367269201854505334086971179411970760252062385031171811699907081529920064245926048155652363845225662900089252537912839244449766215442059691679 : Rat) / (8678436279296875 * 2 ^ 507)), ((5583691875243535604121901274572103676896194943836180768820698009655171485897347627546338261047316222160367148125833136284285418314081233285424336392769720066324194457953 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS002G018082F02AtanValue : QI := ⟨((1688386964679 : Rat) / 1099511627776), ((1688386964681 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_22b9631f89138e76 : q11EdgeS002G018082F02AtanSeries.lo = N3.frac (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d06f864f6c60a20c : q11EdgeS002G018082F02AtanSeries.hi = N3.frac (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanSeries_exact : atser q11EdgeS002G018082F02AtanRatio = q11EdgeS002G018082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082F02AtanRatio q11EdgeS002G018082F02AtanDown q11EdgeS002G018082F02AtanUp q11EdgeS002G018082F02AtanH0 q11EdgeS002G018082F02AtanP6 q11EdgeS002G018082F02AtanSeries
    q11EdgeS002G018082F02AtanDown_exact q11EdgeS002G018082F02AtanUp_exact q11EdgeS002G018082F02AtanH0_exact q11EdgeS002G018082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F02AtanDown = N3.frac (19368938919) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G018082F02AtanUp = N3.frac (38737877839) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082F02AtanH0 = N3.frac (88224002203784774640076072552199606540445915734742349494740013054542035769769206484512590807135689124035358767436041863) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ee7da04fc187b608
  have hBridge7 : q11EdgeS002G018082F02AtanP6 = N3.frac (2787853544409790367124072109401460344017883745419446065209969652335771854225794735991945221032950681667083423782384296755361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3075955abf09a234
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (19368938919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19368938919 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (19368938919 : Int) * (88224002203784774640076072552199606540445915734742349494740013054542035769769206484512590807135689124035358767436041863 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (1708805309874828690625813658776966618177729844889245573566169824638687306342572907125623090829852071988413478762719821083573966097 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanH0) = N3.frac (1708805309874828690625813658776966618177729844889245573566169824638687306342572907125623090829852071988413478762719821083573966097) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19368938919 : Int) * (2787853544409790367124072109401460344017883745419446065209969652335771854225794735991945221032950681667083423782384296755361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (53997765016790883526420738381548371052683117308672196871866793105935230723218790275659717862181175839549151928118393392039357094794759 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanP6) = N3.frac (53997765016790883526420738381548371052683117308672196871866793105935230723218790275659717862181175839549151928118393392039357094794759) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (53997765016790883526420738381548371052683117308672196871866793105935230723218790275659717862181175839549151928118393392039357094794759 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (53997765016790883526420738381548371052683117308672196871866793105935230723218790275659717862181175839549151928118393392039357094794759 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanP6) / (13 : Rat)) = N3.frac (53997765016790883526420738381548371052683117308672196871866793105935230723218790275659717862181175839549151928118393392039357094794759) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((1708805309874828690625813658776966618177729844889245573566169824638687306342572907125623090829852071988413478762719821083573966097 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (53997765016790883526420738381548371052683117308672196871866793105935230723218790275659717862181175839549151928118393392039357094794759 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanH0) - ((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanP6) / (13 : Rat))) = N3.frac (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((1708805309874828690625813658776966618177729844889245573566169824638687306342572907125623090829852071988413478762719821083573966097 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (53997765016790883526420738381548371052683117308672196871866793105935230723218790275659717862181175839549151928118393392039357094794759 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6713911294357337395724493550572546729088269093742046676652161032875941037372119510511839407056539052821643863328325070225330404635042807062882887939490549 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanH0) + ((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanP6) / (13 : Rat))) = N3.frac (6713911294357337395724493550572546729088269093742046676652161032875941037372119510511839407056539052821643863328325070225330404635042807062882887939490549) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38737877839 : Int) * 549755813888 - (19368938919 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G018082F02AtanUp - q11EdgeS002G018082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((6713911294357337395724493550572546729088269093742046676652161032875941037372119510511839407056539052821643863328325070225330404635042807062882887939490549 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanH0) + ((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G018082F02AtanUp - q11EdgeS002G018082F02AtanDown)) = N3.frac (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082F02AtanSeries.lo = N3.frac (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22b9631f89138e76
  have hBridge52 : q11EdgeS002G018082F02AtanSeries.hi = N3.frac (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d06f864f6c60a20c
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanH0) - ((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanP6) / (13 : Rat))) = q11EdgeS002G018082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanH0) + ((q11EdgeS002G018082F02AtanDown * q11EdgeS002G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G018082F02AtanUp - q11EdgeS002G018082F02AtanDown)) = q11EdgeS002G018082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_920fd80e3f4f853a : q11EdgeS002G018082F02AtanShifted.lo = N3.frac (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed7ea4d5447855a8 : q11EdgeS002G018082F02AtanShifted.hi = N3.frac (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanShifted_exact : atanS q11EdgeS002G018082F02AtanReduced = q11EdgeS002G018082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082F02AtanReduced q11EdgeS002G018082F02AtanRatio q11EdgeS002G018082F02AtanIndex q11EdgeS002G018082F02AtanSeries q11EdgeS002G018082F02AtanShifted
    q11EdgeS002G018082F02AtanIndex_exact q11EdgeS002G018082F02AtanRatio_exact q11EdgeS002G018082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F02AtanSeries.lo = N3.frac (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22b9631f89138e76
  have hBridge5 : q11EdgeS002G018082F02AtanSeries.hi = N3.frac (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d06f864f6c60a20c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082F02AtanSeries.lo) = N3.frac (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082F02AtanSeries.hi) = N3.frac (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082F02AtanShifted.lo = N3.frac (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_920fd80e3f4f853a
  have hBridge17 : q11EdgeS002G018082F02AtanShifted.hi = N3.frac (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed7ea4d5447855a8
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082F02AtanSeries.lo) = q11EdgeS002G018082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082F02AtanSeries.hi) = q11EdgeS002G018082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_74d004924c1e4514 : q11EdgeS002G018082F02AtanPositive.lo = N3.frac (5583691875240228487836080405367269201854505334086971179411970760252062385031171811699907081529920064245926048155652363845225662900089252537912839244449766215442059691679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6ca5e5cf12d01a6 : q11EdgeS002G018082F02AtanPositive.hi = N3.frac (5583691875243535604121901274572103676896194943836180768820698009655171485897347627546338261047316222160367148125833136284285418314081233285424336392769720066324194457953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F02AtanPositive_exact : atanP q11EdgeS002G018082F02AtanMagnitude = q11EdgeS002G018082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082F02AtanMagnitude q11EdgeS002G018082F02AtanReduced q11EdgeS002G018082F02AtanShifted q11EdgeS002G018082F02AtanPositive
    q11EdgeS002G018082F02AtanReduced_exact q11EdgeS002G018082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F02AtanMagnitude = N3.frac (384364287390652088821) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (1 : Int) * 13541882081250000000 < (384364287390652088821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370822405309402088820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082F02AtanShifted.lo = N3.frac (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_920fd80e3f4f853a
  have hBridge24 : q11EdgeS002G018082F02AtanShifted.hi = N3.frac (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed7ea4d5447855a8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (6713911294530725529317483841744254094756712778936823551031135870966873217136468160556150119599842187208104904206953152947527671897912537157374607887532789 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5583691875240228487836080405367269201854505334086971179411970760252062385031171811699907081529920064245926048155652363845225662900089252537912839244449766215442059691679 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082F02AtanShifted.hi) = N3.frac (5583691875240228487836080405367269201854505334086971179411970760252062385031171811699907081529920064245926048155652363845225662900089252537912839244449766215442059691679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (6713911294357337391944649999397184882238817407033660702964342821268887256341443993096373256431223733525463612975642761456889769666755269620127891303857419 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5583691875243535604121901274572103676896194943836180768820698009655171485897347627546338261047316222160367148125833136284285418314081233285424336392769720066324194457953 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082F02AtanShifted.lo) = N3.frac (5583691875243535604121901274572103676896194943836180768820698009655171485897347627546338261047316222160367148125833136284285418314081233285424336392769720066324194457953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082F02AtanPositive.lo = N3.frac (5583691875240228487836080405367269201854505334086971179411970760252062385031171811699907081529920064245926048155652363845225662900089252537912839244449766215442059691679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74d004924c1e4514
  have hBridge46 : q11EdgeS002G018082F02AtanPositive.hi = N3.frac (5583691875243535604121901274572103676896194943836180768820698009655171485897347627546338261047316222160367148125833136284285418314081233285424336392769720066324194457953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6ca5e5cf12d01a6
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5583691875240228487836080405367269201854505334086971179411970760252062385031171811699907081529920064245926048155652363845225662900089252537912839244449766215442059691679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5583691875240228487836080405367269201854505334086971179411970760252062385031171811699907081529920064245926048155652363845225662900089252537912839244449766215442059691679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082F02AtanShifted.hi) = q11EdgeS002G018082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5583691875243535604121901274572103676896194943836180768820698009655171485897347627546338261047316222160367148125833136284285418314081233285424336392769720066324194457953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5583691875243535604121901274572103676896194943836180768820698009655171485897347627546338261047316222160367148125833136284285418314081233285424336392769720066324194457953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082F02AtanShifted.lo) = q11EdgeS002G018082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082F02AtanValue_exact : atanI q11EdgeS002G018082F02AtanArgument = q11EdgeS002G018082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082F02AtanArgument q11EdgeS002G018082F02AtanMagnitude q11EdgeS002G018082F02AtanPositive q11EdgeS002G018082F02AtanValue
    q11EdgeS002G018082F02AtanMagnitude_exact q11EdgeS002G018082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F02AtanArgument = N3.frac (384364287390652088821) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (0 : Int) * 13541882081250000000 ≤ (384364287390652088821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384364287390652088821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082F02AtanPositive.lo = N3.frac (5583691875240228487836080405367269201854505334086971179411970760252062385031171811699907081529920064245926048155652363845225662900089252537912839244449766215442059691679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74d004924c1e4514
  have hBridge10 : q11EdgeS002G018082F02AtanPositive.hi = N3.frac (5583691875243535604121901274572103676896194943836180768820698009655171485897347627546338261047316222160367148125833136284285418314081233285424336392769720066324194457953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6ca5e5cf12d01a6
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1688386964679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5583691875240228487836080405367269201854505334086971179411970760252062385031171811699907081529920064245926048155652363845225662900089252537912839244449766215442059691679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3545429244271821249812218308673434757864558188872411048932029267020881644765933328601402364825431220852600385430549783208934833370095610219555831544150159012133972475904 rfl
  have hInt13 : (5583691875240228487836080405367269201854505334086971179411970760252062385031171811699907081529920064245926048155652363845225662900089252537912839244449766215442059691679 : Int) * 1099511627776 < ((1688386964679 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90783467136246501301066144589645355071408927703747347588716759550751356611329665714730184022924227154366023939664651139682968701139384505210965460649840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS002G018082F02AtanPositive.lo) = N3.frac (1688386964679) 1099511627776 := root129_rdn_cert (1688386964679 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1688386964681 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5583691875243535604121901274572103676896194943836180768820698009655171485897347627546338261047316222160367148125833136284285418314081233285424336392769720066324194457953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3545429343531176666457678277140942921628225852474560024030895129137991464903031765817189513532554938335040141507964787031068549205680106318843596783965729395861018902527 rfl
  have hInt17 : (5583691875243535604121901274572103676896194943836180768820698009655171485897347627546338261047316222160367148125833136284285418314081233285424336392769720066324194457953 : Int) * 1099511627776 ≤ (1688386964681 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 90783367876891084655606176122137191307741264101598372489850897433641536474231228498943035315800509671926267862249647317549252865554888405923200220834270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS002G018082F02AtanPositive.hi) = N3.frac (1688386964681) 1099511627776 := root129_rup_cert (1688386964681 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082F02AtanValue.lo = N3.frac (1688386964679) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G018082F02AtanValue.hi = N3.frac (1688386964681) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688386964679 : Int) * 1099511627776 = (1688386964679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082F02AtanPositive.lo) = q11EdgeS002G018082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688386964681 : Int) * 1099511627776 = (1688386964681 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082F02AtanPositive.hi) = q11EdgeS002G018082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082F02 : EV := ⟨⟨((3454636422543 : Rat) / 1099511627776), ((3454636422671 : Rat) / 1099511627776)⟩, ⟨((873115529667 : Rat) / 549755813888), ((54569720605 : Rat) / 34359738368)⟩, ⟨((1688386964679 : Rat) / 1099511627776), ((1688386964681 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G018082F02AtU_exact : edge q11EdgeS002G018082F02U q11EdgeS002G018082Y = q11EdgeS002G018082F02 := by
  refine q11Edge082_exact q11EdgeS002G018082F02U q11EdgeS002G018082Y q11EdgeS002G018082F02LogArgument q11EdgeS002G018082F02AtanArgument q11EdgeS002G018082F02LogValue q11EdgeS002G018082F02AtanValue q11EdgeS002G018082F02
    q11EdgeS002G018082F02LogArgument_exact q11EdgeS002G018082F02AtanArgument_exact q11EdgeS002G018082F02LogValue_exact q11EdgeS002G018082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F02U = N3.frac (384364287390652088821) (78572607196634645000) := rfl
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
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (384364287390652088821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384364287390652088821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082F02LogValue.lo = N3.frac (873115529667) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G018082F02LogValue.hi = N3.frac (54569720605) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (873115529667 : Int) * (549755813888 : Int) = (873115529667 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.lo) = N3.frac (873115529667) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (54569720605 : Int) * (34359738368 : Int) = (54569720605 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.hi) = N3.frac (54569720605) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082F02AtanValue.lo = N3.frac (1688386964679) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G018082F02AtanValue.hi = N3.frac (1688386964681) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((873115529667 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323359715779 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.lo) - (1 : Rat)) = N3.frac (323359715779) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (384364287390652088821 : Int) * (323359715779 : Int) * (43195747618688005316552949760000 : Int) = (124287926726239132982631223206559 : Int) * 78572607196634645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.lo) - (1 : Rat))) = N3.frac (124287926726239132982631223206559) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (1688386964679 : Int) * (1079893690467200132913823744 : Int) = (285799214790032834477109375 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082F02AtanValue.lo) = N3.frac (285799214790032834477109375) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((124287926726239132982631223206559 : Int) * 1079893690467200132913823744 + (285799214790032834477109375 : Int) * 43195747618688005316552949760000) * (43195747618688005316552949760000 : Int) = (135719895317840446361715598206559 : Int) * 43195747618688005316552949760000 * 1079893690467200132913823744 := rfl
  have hBridge57 : ((q11EdgeS002G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F02AtanValue.lo)) = N3.frac (135719895317840446361715598206559) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((54569720605 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (20209982237 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.hi) - (1 : Rat)) = N3.frac (20209982237) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2699734226168000332284559360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (384364287390652088821 : Int) * (20209982237 : Int) * (2699734226168000332284559360000 : Int) = (7767995420702241794919356272577 : Int) * 78572607196634645000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS002G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.hi) - (1 : Rat))) = N3.frac (7767995420702241794919356272577) (2699734226168000332284559360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (1688386964681 : Int) * (1079893690467200132913823744 : Int) = (285799214790371381529140625 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082F02AtanValue.hi) = N3.frac (285799214790371381529140625) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2699734226168000332284559360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2699734226168000332284559360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7767995420702241794919356272577 : Int) * 1079893690467200132913823744 + (285799214790371381529140625 : Int) * 2699734226168000332284559360000) * (2699734226168000332284559360000 : Int) = (8482493457678170248742207835077 : Int) * 2699734226168000332284559360000 * 1079893690467200132913823744 := rfl
  have hBridge77 : ((q11EdgeS002G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F02AtanValue.hi)) = N3.frac (8482493457678170248742207835077) (2699734226168000332284559360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43195747618688005316552949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3454636422543 : Int) * 43195747618688005316552949760000 ≤ (135719895317840446361715598206559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12428094179287652742861930102784 rfl
  have hInt80 : (135719895317840446361715598206559 : Int) * 1099511627776 < ((3454636422543 : Int)+1) * 43195747618688005316552949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30767653439400352573691019657215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F02AtanValue.lo))) = N3.frac (3454636422543) 1099511627776 := root129_rdn_cert (3454636422543 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2699734226168000332284559360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3454636422671 : Int)-1) * 2699734226168000332284559360000 < (8482493457678170248742207835077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2214165384898297433948529098751 rfl
  have hInt84 : (8482493457678170248742207835077 : Int) * 1099511627776 ≤ (3454636422671 : Int) * 2699734226168000332284559360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485568841269702898336030261248 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F02AtanValue.hi))) = N3.frac (3454636422671) 1099511627776 := root129_rup_cert (3454636422671 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082F02.g.lo = N3.frac (3454636422543) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3454636422543 : Int) * 1099511627776 = (3454636422543 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F02AtanValue.lo))) = q11EdgeS002G018082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082F02.g.hi = N3.frac (3454636422671) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3454636422671 : Int) * 1099511627776 = (3454636422671 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F02AtanValue.hi))) = q11EdgeS002G018082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082F02.l.lo = N3.frac (873115529667) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (873115529667 : Int) * 549755813888 = (873115529667 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.lo) = q11EdgeS002G018082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082F02.l.hi = N3.frac (54569720605) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (54569720605 : Int) * 34359738368 = (54569720605 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F02LogValue.hi) = q11EdgeS002G018082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082F02.a.lo = N3.frac (1688386964679) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1688386964679 : Int) * 1099511627776 = (1688386964679 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G018082F02AtanValue.lo = q11EdgeS002G018082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082F02.a.hi = N3.frac (1688386964681) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1688386964681 : Int) * 1099511627776 = (1688386964681 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G018082F02AtanValue.hi = q11EdgeS002G018082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082F02_exact : edge (q11EdgeS002G018082X + frequencyEdge 2) q11EdgeS002G018082Y = q11EdgeS002G018082F02 := by
  rw [q11EdgeS002G018082F02U_exact]
  exact q11EdgeS002G018082F02AtU_exact

end Li2Lean.P0.Q11Data
end
