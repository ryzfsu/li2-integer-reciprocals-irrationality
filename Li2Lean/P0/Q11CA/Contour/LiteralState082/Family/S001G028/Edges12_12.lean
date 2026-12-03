/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G028.Coordinates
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
def q11EdgeS001G028082F03U : Rat := ((29578317977628682036581 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082F03LogArgument : Rat := ((875239447532888890689559268936393633822169561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082F03AtanArgument : Rat := ((9859439325876227345527 : Rat) / 200707954550000000000)
theorem q11EdgeS001G028082F03U_exact : q11EdgeS001G028082X + frequencyEdge 3 = q11EdgeS001G028082F03U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 2 + (7 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (29578317977628682036581 : Int) * 5013827087476470845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G028082X + frequencyEdge 3) = N3.frac (29578317977628682036581) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082F03U = N3.frac (29578317977628682036581) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29578317977628682036581 : Int) * 5013827087476470845000 = (29578317977628682036581 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X + frequencyEdge 3) = q11EdgeS001G028082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082F03LogArgument_exact : q11EdgeS001G028082F03U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082F03LogArgument := by
  have hBridge1 : q11EdgeS001G028082F03U = N3.frac (29578317977628682036581) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29578317977628682036581 : Int) * (29578317977628682036581 : Int) * (25138462063112790426880581496135014025000000 : Int) = (874876894385712086898236768936393633822169561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082F03U * q11EdgeS001G028082F03U) = N3.frac (874876894385712086898236768936393633822169561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03U ^ 2) = (q11EdgeS001G028082F03U * q11EdgeS001G028082F03U) := pow_two q11EdgeS001G028082F03U
  have hBridge8 : (q11EdgeS001G028082F03U ^ 2) = N3.frac (874876894385712086898236768936393633822169561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt10 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120424772730000000 : Int) * (120424772730000000 : Int) * (1005538482524511617075223259845400561 : Int) = (14502125887072151652900000000000000 : Int) * 1002765417495294169 * 1002765417495294169 := rfl
  have hBridge14 : (q11EdgeS001G028082Y * q11EdgeS001G028082Y) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G028082Y ^ 2) = (q11EdgeS001G028082Y * q11EdgeS001G028082Y) := pow_two q11EdgeS001G028082Y
  have hBridge16 : (q11EdgeS001G028082Y ^ 2) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := hBridge15.trans hBridge14
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((874876894385712086898236768936393633822169561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (875239447532888890689559268936393633822169561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082F03U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (875239447532888890689559268936393633822169561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082F03LogArgument = N3.frac (875239447532888890689559268936393633822169561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (875239447532888890689559268936393633822169561 : Int) * 25138462063112790426880581496135014025000000 = (875239447532888890689559268936393633822169561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082F03U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082F03AtanArgument_exact : q11EdgeS001G028082F03U / q11EdgeS001G028082Y = q11EdgeS001G028082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G028082F03U = N3.frac (29578317977628682036581) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29578317977628682036581 : Int) * 1002765417495294169 * (200707954550000000000 : Int) = (9859439325876227345527 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082F03U / q11EdgeS001G028082Y) = N3.frac (9859439325876227345527) (200707954550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082F03AtanArgument = N3.frac (9859439325876227345527) (200707954550000000000) := rfl
  have hInt10 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9859439325876227345527 : Int) * 200707954550000000000 = (9859439325876227345527 : Int) * 200707954550000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082F03U / q11EdgeS001G028082Y) = q11EdgeS001G028082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082F03LogK : Int := 5
def q11EdgeS001G028082F03LogDown : Rat := ((1196294282087 : Rat) / 1099511627776)
def q11EdgeS001G028082F03LogUp : Rat := ((149536785261 : Rat) / 137438953472)
def q11EdgeS001G028082F03LogY : Rat := ((96782654311 : Rat) / 2295805909863)
theorem q11EdgeS001G028082F03LogK_exact : logRed q11EdgeS001G028082F03LogArgument = q11EdgeS001G028082F03LogK := by
  have hBridge1 : q11EdgeS001G028082F03LogArgument = N3.frac (875239447532888890689559268936393633822169561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2225086296540139379783752122352931378031959 : Int) * 875239447532888890689559268936393633822169561 + (77470264330706819506210333967103626211327751 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082F03LogArgument.num = (875239447532888890689559268936393633822169561 : Int) ∧ q11EdgeS001G028082F03LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (-2225086296540139379783752122352931378031959) (77470264330706819506210333967103626211327751) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 875239447532888890689559268936393633822169561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (875239447532888890689559268936393633822169561 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 875239447532888890689559268936393633822169561 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (804430786019609293660178607876320448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (875239447532888890689559268936393633822169561 : Int) * 1 * (804430786019609293660178607876320448800000000 : Int) = (875239447532888890689559268936393633822169561 : Int) * 25138462063112790426880581496135014025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082F03LogArgument / pow2z (5 : Int)) = N3.frac (875239447532888890689559268936393633822169561) (804430786019609293660178607876320448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (804430786019609293660178607876320448800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804430786019609293660178607876320448799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (875239447532888890689559268936393633822169561 : Int) * 3 ≤ (4 : Int) * 804430786019609293660178607876320448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592004801479770502572036624696100893733491317 rfl
  have hBridge42 : (q11EdgeS001G028082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (804430786019609293660178607876320448800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804430786019609293660178607876320448799999999 rfl
  have hInt45 : (2 : Int) * 804430786019609293660178607876320448800000000 ≤ (875239447532888890689559268936393633822169561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016856770559448084748320591056540003866508683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G028082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G028082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 875239447532888890689559268936393633822169561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G028082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G028082F03LogDown_exact : rdn (q11EdgeS001G028082F03LogArgument / pow2z q11EdgeS001G028082F03LogK) = q11EdgeS001G028082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G028082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F03LogArgument = N3.frac (875239447532888890689559268936393633822169561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804430786019609293660178607876320448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875239447532888890689559268936393633822169561 : Int) * 1 * (804430786019609293660178607876320448800000000 : Int) = (875239447532888890689559268936393633822169561 : Int) * 25138462063112790426880581496135014025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F03LogArgument / pow2z q11EdgeS001G028082F03LogK) = N3.frac (875239447532888890689559268936393633822169561) (804430786019609293660178607876320448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804430786019609293660178607876320448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196294282087 : Int) * 804430786019609293660178607876320448800000000 ≤ (875239447532888890689559268936393633822169561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643995234387714626684861546543701885389326336 rfl
  have hInt18 : (875239447532888890689559268936393633822169561 : Int) * 1099511627776 < ((1196294282087 : Int)+1) * 804430786019609293660178607876320448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160435551631894666975317061332618563410673663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082F03LogArgument / pow2z q11EdgeS001G028082F03LogK)) = N3.frac (1196294282087) 1099511627776 := root129_rdn_cert (1196294282087 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082F03LogDown = N3.frac (1196294282087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196294282087 : Int) * 1099511627776 = (1196294282087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082F03LogArgument / pow2z q11EdgeS001G028082F03LogK)) = q11EdgeS001G028082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082F03LogUp_exact : rup (q11EdgeS001G028082F03LogArgument / pow2z q11EdgeS001G028082F03LogK) = q11EdgeS001G028082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G028082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F03LogArgument = N3.frac (875239447532888890689559268936393633822169561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804430786019609293660178607876320448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875239447532888890689559268936393633822169561 : Int) * 1 * (804430786019609293660178607876320448800000000 : Int) = (875239447532888890689559268936393633822169561 : Int) * 25138462063112790426880581496135014025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F03LogArgument / pow2z q11EdgeS001G028082F03LogK) = N3.frac (875239447532888890689559268936393633822169561) (804430786019609293660178607876320448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804430786019609293660178607876320448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196294282088 : Int)-1) * 804430786019609293660178607876320448800000000 < (875239447532888890689559268936393633822169561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643995234387714626684861546543701885389326335 rfl
  have hInt18 : (875239447532888890689559268936393633822169561 : Int) * 1099511627776 ≤ (1196294282088 : Int) * 804430786019609293660178607876320448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160435551631894666975317061332618563410673664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082F03LogArgument / pow2z q11EdgeS001G028082F03LogK)) = N3.frac (1196294282088) 1099511627776 := root129_rup_cert (1196294282088 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082F03LogUp = N3.frac (149536785261) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196294282088 : Int) * 137438953472 = (149536785261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082F03LogArgument / pow2z q11EdgeS001G028082F03LogK)) = q11EdgeS001G028082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082F03LogY_exact : logCoordinate q11EdgeS001G028082F03LogDown = q11EdgeS001G028082F03LogY := by
  have hBridge1 : q11EdgeS001G028082F03LogDown = N3.frac (1196294282087) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196294282087 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (96782654311 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082F03LogDown - (1 : Rat)) = N3.frac (96782654311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196294282087 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2295805909863 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082F03LogDown + (1 : Rat)) = N3.frac (2295805909863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96782654311 : Int) * 1099511627776 * (2295805909863 : Int) = (96782654311 : Int) * 1099511627776 * (2295805909863 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082F03LogDown - (1 : Rat)) / (q11EdgeS001G028082F03LogDown + (1 : Rat))) = N3.frac (96782654311) (2295805909863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082F03LogDown = ((q11EdgeS001G028082F03LogDown - (1 : Rat)) / (q11EdgeS001G028082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082F03LogDown = N3.frac (96782654311) (2295805909863) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt23 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96782654311 : Int) * 2295805909863 = (96782654311 : Int) * 2295805909863 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082F03LogDown = q11EdgeS001G028082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082F03LogH0 : Rat := ((2763674130023326243489770970349550661977165389698449431136225511894362679387733270144982241953140305505809404426366594055444 : Rat) / 2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095)
def q11EdgeS001G028082F03LogH1 : Rat := ((174864317766250284715123689040465748695844425037984995624472646068595580031643496225695306436678669 : Rat) / 524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255)
def q11EdgeS001G028082F03LogH2 : Rat := ((19909959976686059427591854898138628813569380878428434738626603238313836704 : Rat) / 99423417621980050669974508628416165625302944698807850352599065502816131895)
def q11EdgeS001G028082F03LogH3 : Rat := ((3777888153508889251529143536176978215940458658855 : Rat) / 26408661160011321590398895584595293623130830695837)
def q11EdgeS001G028082F03LogH4 : Rat := ((716818203369876454684308 : Rat) / 6441996948153405565274051)
def q11EdgeS001G028082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082F03LogP1 : Rat := ((9366882175482526884721 : Rat) / 5270724775761877280678769)
def q11EdgeS001G028082F03LogP2 : Rat := ((87738481689372275576135661690828553223247841 : Rat) / 27780539661830091543146890160418425759397367355361)
def q11EdgeS001G028082F03LogP3 : Rat := ((821836020240081231273016290221431792455226482714263498951419137361 : Rat) / 146423578679643347350326094525485625739082518556426106882918623740511030609)
def q11EdgeS001G028082F03LogP4 : Rat := ((7698041169156314080361219946385906731276792324605787853159790831241576966647744511161281 : Rat) / 771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321)
def q11EdgeS001G028082F03LogP5 : Rat := ((72106644613500949971844029502140332939517779234428622838751676771076176873802304739838576626617954934925687601 : Rat) / 4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849)
def q11EdgeS001G028082F03LogP6 : Rat := ((675414444164055207229869480311060381179105830861625868104082048125172114835228560647006586645383553374969515140419072492749386044321 : Rat) / 21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881)
theorem q11EdgeS001G028082F03LogH6_exact : hsum (q11EdgeS001G028082F03LogY ^ 2) 6 0 = q11EdgeS001G028082F03LogH6 := by
  have hBridge1 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt2 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge6 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge8 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082F03LogH5_exact : hsum (q11EdgeS001G028082F03LogY ^ 2) 5 1 = q11EdgeS001G028082F03LogH5 := by
  have hBridge1 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt2 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge6 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge8 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9366882175482526884721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5270724775761877280678769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH6)) = q11EdgeS001G028082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 5 0 q11EdgeS001G028082F03LogH6 q11EdgeS001G028082F03LogH5 q11EdgeS001G028082F03LogH6_exact hBridge32
theorem q11EdgeS001G028082F03LogH4_exact : hsum (q11EdgeS001G028082F03LogY ^ 2) 4 2 = q11EdgeS001G028082F03LogH4 := by
  have hBridge1 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt2 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge6 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge8 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F03LogH4 = N3.frac (716818203369876454684308) (6441996948153405565274051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57977972533380650087466459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9366882175482526884721 : Int) * (1 : Int) * (57977972533380650087466459 : Int) = (9366882175482526884721 : Int) * 5270724775761877280678769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH5) = N3.frac (9366882175482526884721) (57977972533380650087466459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57977972533380650087466459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6441996948153405565274051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57977972533380650087466459 + (9366882175482526884721 : Int) * 9) * (6441996948153405565274051 : Int) = (716818203369876454684308 : Int) * 9 * 57977972533380650087466459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH5)) = N3.frac (716818203369876454684308) (6441996948153405565274051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6441996948153405565274051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6441996948153405565274051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (716818203369876454684308 : Int) * 6441996948153405565274051 = (716818203369876454684308 : Int) * 6441996948153405565274051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH5)) = q11EdgeS001G028082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 4 1 q11EdgeS001G028082F03LogH5 q11EdgeS001G028082F03LogH4 q11EdgeS001G028082F03LogH5_exact hBridge32
theorem q11EdgeS001G028082F03LogH3_exact : hsum (q11EdgeS001G028082F03LogY ^ 2) 3 3 = q11EdgeS001G028082F03LogH3 := by
  have hBridge1 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt2 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge6 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge8 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F03LogH3 = N3.frac (3777888153508889251529143536176978215940458658855) (26408661160011321590398895584595293623130830695837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F03LogH4 = N3.frac (716818203369876454684308) (6441996948153405565274051) := rfl
  have hInt19 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6441996948153405565274051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3772665880001617370056985083513613374732975813691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9366882175482526884721 : Int) * (716818203369876454684308 : Int) * (3772665880001617370056985083513613374732975813691 : Int) = (746039072467411638879778951909263029640406452 : Int) * 5270724775761877280678769 * 6441996948153405565274051 := rfl
  have hBridge23 : ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH4) = N3.frac (746039072467411638879778951909263029640406452) (3772665880001617370056985083513613374732975813691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3772665880001617370056985083513613374732975813691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26408661160011321590398895584595293623130830695837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3772665880001617370056985083513613374732975813691 + (746039072467411638879778951909263029640406452 : Int) * 7) * (26408661160011321590398895584595293623130830695837 : Int) = (3777888153508889251529143536176978215940458658855 : Int) * 7 * 3772665880001617370056985083513613374732975813691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH4)) = N3.frac (3777888153508889251529143536176978215940458658855) (26408661160011321590398895584595293623130830695837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26408661160011321590398895584595293623130830695837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26408661160011321590398895584595293623130830695837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3777888153508889251529143536176978215940458658855 : Int) * 26408661160011321590398895584595293623130830695837 = (3777888153508889251529143536176978215940458658855 : Int) * 26408661160011321590398895584595293623130830695837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH4)) = q11EdgeS001G028082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 3 2 q11EdgeS001G028082F03LogH4 q11EdgeS001G028082F03LogH3 q11EdgeS001G028082F03LogH4_exact hBridge32
theorem q11EdgeS001G028082F03LogH2_exact : hsum (q11EdgeS001G028082F03LogY ^ 2) 2 4 = q11EdgeS001G028082F03LogH2 := by
  have hBridge1 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt2 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge6 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge8 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F03LogH2 = N3.frac (19909959976686059427591854898138628813569380878428434738626603238313836704) (99423417621980050669974508628416165625302944698807850352599065502816131895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F03LogH3 = N3.frac (3777888153508889251529143536176978215940458658855) (26408661160011321590398895584595293623130830695837) := rfl
  have hInt19 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26408661160011321590398895584595293623130830695837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19884683524396010133994901725683233125060588939761570070519813100563226379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9366882175482526884721 : Int) * (3777888153508889251529143536176978215940458658855 : Int) * (19884683524396010133994901725683233125060588939761570070519813100563226379 : Int) = (5055290458009858719390634491079137701758387733372933621358027550122065 : Int) * 5270724775761877280678769 * 26408661160011321590398895584595293623130830695837 := rfl
  have hBridge23 : ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH3) = N3.frac (5055290458009858719390634491079137701758387733372933621358027550122065) (19884683524396010133994901725683233125060588939761570070519813100563226379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19884683524396010133994901725683233125060588939761570070519813100563226379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99423417621980050669974508628416165625302944698807850352599065502816131895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19884683524396010133994901725683233125060588939761570070519813100563226379 + (5055290458009858719390634491079137701758387733372933621358027550122065 : Int) * 5) * (99423417621980050669974508628416165625302944698807850352599065502816131895 : Int) = (19909959976686059427591854898138628813569380878428434738626603238313836704 : Int) * 5 * 19884683524396010133994901725683233125060588939761570070519813100563226379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH3)) = N3.frac (19909959976686059427591854898138628813569380878428434738626603238313836704) (99423417621980050669974508628416165625302944698807850352599065502816131895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99423417621980050669974508628416165625302944698807850352599065502816131895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99423417621980050669974508628416165625302944698807850352599065502816131895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19909959976686059427591854898138628813569380878428434738626603238313836704 : Int) * 99423417621980050669974508628416165625302944698807850352599065502816131895 = (19909959976686059427591854898138628813569380878428434738626603238313836704 : Int) * 99423417621980050669974508628416165625302944698807850352599065502816131895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH3)) = q11EdgeS001G028082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 2 3 q11EdgeS001G028082F03LogH3 q11EdgeS001G028082F03LogH2 q11EdgeS001G028082F03LogH3_exact hBridge32
theorem q11EdgeS001G028082F03LogH1_exact : hsum (q11EdgeS001G028082F03LogY ^ 2) 1 5 = q11EdgeS001G028082F03LogH1 := by
  have hBridge1 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt2 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge6 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge8 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F03LogH1 = N3.frac (174864317766250284715123689040465748695844425037984995624472646068595580031643496225695306436678669) (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F03LogH2 = N3.frac (19909959976686059427591854898138628813569380878428434738626603238313836704) (99423417621980050669974508628416165625302944698807850352599065502816131895) := rfl
  have hInt19 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99423417621980050669974508628416165625302944698807850352599065502816131895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9366882175482526884721 : Int) * (19909959976686059427591854898138628813569380878428434738626603238313836704 : Int) * (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 : Int) = (186494249220191156585770966865586533127837129218939349014053092898532904825196017173690226599584 : Int) * 5270724775761877280678769 * 99423417621980050669974508628416165625302944698807850352599065502816131895 := rfl
  have hBridge23 : ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH2) = N3.frac (186494249220191156585770966865586533127837129218939349014053092898532904825196017173690226599584) (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 + (186494249220191156585770966865586533127837129218939349014053092898532904825196017173690226599584 : Int) * 3) * (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 : Int) = (174864317766250284715123689040465748695844425037984995624472646068595580031643496225695306436678669 : Int) * 3 * 524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH2)) = N3.frac (174864317766250284715123689040465748695844425037984995624472646068595580031643496225695306436678669) (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174864317766250284715123689040465748695844425037984995624472646068595580031643496225695306436678669 : Int) * 524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 = (174864317766250284715123689040465748695844425037984995624472646068595580031643496225695306436678669 : Int) * 524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH2)) = q11EdgeS001G028082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 1 4 q11EdgeS001G028082F03LogH2 q11EdgeS001G028082F03LogH1 q11EdgeS001G028082F03LogH2_exact hBridge32
theorem q11EdgeS001G028082F03LogH0_exact : hsum (q11EdgeS001G028082F03LogY ^ 2) 0 6 = q11EdgeS001G028082F03LogH0 := by
  have hBridge1 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt2 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge6 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge8 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F03LogH0 = N3.frac (2763674130023326243489770970349550661977165389698449431136225511894362679387733270144982241953140305505809404426366594055444) (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F03LogH1 = N3.frac (174864317766250284715123689040465748695844425037984995624472646068595580031643496225695306436678669) (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255) := rfl
  have hInt19 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9366882175482526884721 : Int) * (174864317766250284715123689040465748695844425037984995624472646068595580031643496225695306436678669 : Int) * (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 : Int) = (1637933461212602342987378799150549391784019708886534032404380134264829367778146454055444113678353668585867092402682716349 : Int) * 5270724775761877280678769 * 524033470551090280675613754220800486488149763726298168826375778927091141380454900625564848630237255 := rfl
  have hBridge23 : ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH1) = N3.frac (1637933461212602342987378799150549391784019708886534032404380134264829367778146454055444113678353668585867092402682716349) (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 + (1637933461212602342987378799150549391784019708886534032404380134264829367778146454055444113678353668585867092402682716349 : Int) * 1) * (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 : Int) = (2763674130023326243489770970349550661977165389698449431136225511894362679387733270144982241953140305505809404426366594055444 : Int) * 1 * 2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH1)) = N3.frac (2763674130023326243489770970349550661977165389698449431136225511894362679387733270144982241953140305505809404426366594055444) (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2763674130023326243489770970349550661977165389698449431136225511894362679387733270144982241953140305505809404426366594055444 : Int) * 2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 = (2763674130023326243489770970349550661977165389698449431136225511894362679387733270144982241953140305505809404426366594055444 : Int) * 2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082F03LogY ^ 2) * q11EdgeS001G028082F03LogH1)) = q11EdgeS001G028082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 0 5 q11EdgeS001G028082F03LogH1 q11EdgeS001G028082F03LogH0 q11EdgeS001G028082F03LogH1_exact hBridge32
theorem q11EdgeS001G028082F03LogP0_exact : (q11EdgeS001G028082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082F03LogP0 := by
  have hBridge1 : q11EdgeS001G028082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082F03LogP1_exact : (q11EdgeS001G028082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082F03LogP1 := by
  have hBridge1 : q11EdgeS001G028082F03LogP1 = N3.frac (9366882175482526884721) (5270724775761877280678769) := rfl
  have hBridge2 : q11EdgeS001G028082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt4 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge8 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge10 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9366882175482526884721 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 1 * 5270724775761877280678769 := rfl
  have hBridge15 : (q11EdgeS001G028082F03LogP0 * (q11EdgeS001G028082F03LogY ^ 2)) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9366882175482526884721 : Int) * 5270724775761877280678769 = (9366882175482526884721 : Int) * 5270724775761877280678769 := rfl
  have hBridge19 : (q11EdgeS001G028082F03LogP0 * (q11EdgeS001G028082F03LogY ^ 2)) = q11EdgeS001G028082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 0 q11EdgeS001G028082F03LogP0 q11EdgeS001G028082F03LogP1 q11EdgeS001G028082F03LogP0_exact hBridge19
theorem q11EdgeS001G028082F03LogP2_exact : (q11EdgeS001G028082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082F03LogP2 := by
  have hBridge1 : q11EdgeS001G028082F03LogP2 = N3.frac (87738481689372275576135661690828553223247841) (27780539661830091543146890160418425759397367355361) := rfl
  have hBridge2 : q11EdgeS001G028082F03LogP1 = N3.frac (9366882175482526884721) (5270724775761877280678769) := rfl
  have hBridge3 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt4 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge8 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge10 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge9.trans hBridge8
  have hInt11 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27780539661830091543146890160418425759397367355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9366882175482526884721 : Int) * (9366882175482526884721 : Int) * (27780539661830091543146890160418425759397367355361 : Int) = (87738481689372275576135661690828553223247841 : Int) * 5270724775761877280678769 * 5270724775761877280678769 := rfl
  have hBridge15 : (q11EdgeS001G028082F03LogP1 * (q11EdgeS001G028082F03LogY ^ 2)) = N3.frac (87738481689372275576135661690828553223247841) (27780539661830091543146890160418425759397367355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27780539661830091543146890160418425759397367355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27780539661830091543146890160418425759397367355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87738481689372275576135661690828553223247841 : Int) * 27780539661830091543146890160418425759397367355361 = (87738481689372275576135661690828553223247841 : Int) * 27780539661830091543146890160418425759397367355361 := rfl
  have hBridge19 : (q11EdgeS001G028082F03LogP1 * (q11EdgeS001G028082F03LogY ^ 2)) = q11EdgeS001G028082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 1 q11EdgeS001G028082F03LogP1 q11EdgeS001G028082F03LogP2 q11EdgeS001G028082F03LogP1_exact hBridge19
theorem q11EdgeS001G028082F03LogP3_exact : (q11EdgeS001G028082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082F03LogP3 := by
  have hBridge1 : q11EdgeS001G028082F03LogP3 = N3.frac (821836020240081231273016290221431792455226482714263498951419137361) (146423578679643347350326094525485625739082518556426106882918623740511030609) := rfl
  have hBridge2 : q11EdgeS001G028082F03LogP2 = N3.frac (87738481689372275576135661690828553223247841) (27780539661830091543146890160418425759397367355361) := rfl
  have hBridge3 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt4 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge8 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge10 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge9.trans hBridge8
  have hInt11 : (27780539661830091543146890160418425759397367355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146423578679643347350326094525485625739082518556426106882918623740511030609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87738481689372275576135661690828553223247841 : Int) * (9366882175482526884721 : Int) * (146423578679643347350326094525485625739082518556426106882918623740511030609 : Int) = (821836020240081231273016290221431792455226482714263498951419137361 : Int) * 27780539661830091543146890160418425759397367355361 * 5270724775761877280678769 := rfl
  have hBridge15 : (q11EdgeS001G028082F03LogP2 * (q11EdgeS001G028082F03LogY ^ 2)) = N3.frac (821836020240081231273016290221431792455226482714263498951419137361) (146423578679643347350326094525485625739082518556426106882918623740511030609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146423578679643347350326094525485625739082518556426106882918623740511030609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146423578679643347350326094525485625739082518556426106882918623740511030609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (821836020240081231273016290221431792455226482714263498951419137361 : Int) * 146423578679643347350326094525485625739082518556426106882918623740511030609 = (821836020240081231273016290221431792455226482714263498951419137361 : Int) * 146423578679643347350326094525485625739082518556426106882918623740511030609 := rfl
  have hBridge19 : (q11EdgeS001G028082F03LogP2 * (q11EdgeS001G028082F03LogY ^ 2)) = q11EdgeS001G028082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 2 q11EdgeS001G028082F03LogP2 q11EdgeS001G028082F03LogP3 q11EdgeS001G028082F03LogP2_exact hBridge19
theorem q11EdgeS001G028082F03LogP4_exact : (q11EdgeS001G028082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082F03LogP4 := by
  have hBridge1 : q11EdgeS001G028082F03LogP4 = N3.frac (7698041169156314080361219946385906731276792324605787853159790831241576966647744511161281) (771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321) := rfl
  have hBridge2 : q11EdgeS001G028082F03LogP3 = N3.frac (821836020240081231273016290221431792455226482714263498951419137361) (146423578679643347350326094525485625739082518556426106882918623740511030609) := rfl
  have hBridge3 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt4 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge8 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge10 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge9.trans hBridge8
  have hInt11 : (146423578679643347350326094525485625739082518556426106882918623740511030609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (821836020240081231273016290221431792455226482714263498951419137361 : Int) * (9366882175482526884721 : Int) * (771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321 : Int) = (7698041169156314080361219946385906731276792324605787853159790831241576966647744511161281 : Int) * 146423578679643347350326094525485625739082518556426106882918623740511030609 * 5270724775761877280678769 := rfl
  have hBridge15 : (q11EdgeS001G028082F03LogP3 * (q11EdgeS001G028082F03LogY ^ 2)) = N3.frac (7698041169156314080361219946385906731276792324605787853159790831241576966647744511161281) (771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7698041169156314080361219946385906731276792324605787853159790831241576966647744511161281 : Int) * 771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321 = (7698041169156314080361219946385906731276792324605787853159790831241576966647744511161281 : Int) * 771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321 := rfl
  have hBridge19 : (q11EdgeS001G028082F03LogP3 * (q11EdgeS001G028082F03LogY ^ 2)) = q11EdgeS001G028082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 3 q11EdgeS001G028082F03LogP3 q11EdgeS001G028082F03LogP4 q11EdgeS001G028082F03LogP3_exact hBridge19
theorem q11EdgeS001G028082F03LogP5_exact : (q11EdgeS001G028082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082F03LogP5 := by
  have hBridge1 : q11EdgeS001G028082F03LogP5 = N3.frac (72106644613500949971844029502140332939517779234428622838751676771076176873802304739838576626617954934925687601) (4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849) := rfl
  have hBridge2 : q11EdgeS001G028082F03LogP4 = N3.frac (7698041169156314080361219946385906731276792324605787853159790831241576966647744511161281) (771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321) := rfl
  have hBridge3 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt4 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge8 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge10 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge9.trans hBridge8
  have hInt11 : (771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7698041169156314080361219946385906731276792324605787853159790831241576966647744511161281 : Int) * (9366882175482526884721 : Int) * (4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849 : Int) = (72106644613500949971844029502140332939517779234428622838751676771076176873802304739838576626617954934925687601 : Int) * 771758383902514776994994801670633443737093288396911848635207965328988771851215399103104595255440321 * 5270724775761877280678769 := rfl
  have hBridge15 : (q11EdgeS001G028082F03LogP4 * (q11EdgeS001G028082F03LogY ^ 2)) = N3.frac (72106644613500949971844029502140332939517779234428622838751676771076176873802304739838576626617954934925687601) (4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72106644613500949971844029502140332939517779234428622838751676771076176873802304739838576626617954934925687601 : Int) * 4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849 = (72106644613500949971844029502140332939517779234428622838751676771076176873802304739838576626617954934925687601 : Int) * 4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849 := rfl
  have hBridge19 : (q11EdgeS001G028082F03LogP4 * (q11EdgeS001G028082F03LogY ^ 2)) = q11EdgeS001G028082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 4 q11EdgeS001G028082F03LogP4 q11EdgeS001G028082F03LogP5 q11EdgeS001G028082F03LogP4_exact hBridge19
theorem q11EdgeS001G028082F03LogP6_exact : (q11EdgeS001G028082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082F03LogP6 := by
  have hBridge1 : q11EdgeS001G028082F03LogP6 = N3.frac (675414444164055207229869480311060381179105830861625868104082048125172114835228560647006586645383553374969515140419072492749386044321) (21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881) := rfl
  have hBridge2 : q11EdgeS001G028082F03LogP5 = N3.frac (72106644613500949971844029502140332939517779234428622838751676771076176873802304739838576626617954934925687601) (4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849) := rfl
  have hBridge3 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hInt4 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge8 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge10 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge9.trans hBridge8
  have hInt11 : (4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72106644613500949971844029502140332939517779234428622838751676771076176873802304739838576626617954934925687601 : Int) * (9366882175482526884721 : Int) * (21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881 : Int) = (675414444164055207229869480311060381179105830861625868104082048125172114835228560647006586645383553374969515140419072492749386044321 : Int) * 4067726034936930998779808562101498347625743472166447175734718394046689560938479363981183102272662147251183754982746851244849 * 5270724775761877280678769 := rfl
  have hBridge15 : (q11EdgeS001G028082F03LogP5 * (q11EdgeS001G028082F03LogY ^ 2)) = N3.frac (675414444164055207229869480311060381179105830861625868104082048125172114835228560647006586645383553374969515140419072492749386044321) (21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (675414444164055207229869480311060381179105830861625868104082048125172114835228560647006586645383553374969515140419072492749386044321 : Int) * 21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881 = (675414444164055207229869480311060381179105830861625868104082048125172114835228560647006586645383553374969515140419072492749386044321 : Int) * 21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881 := rfl
  have hBridge19 : (q11EdgeS001G028082F03LogP5 * (q11EdgeS001G028082F03LogY ^ 2)) = q11EdgeS001G028082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03LogY ^ 2) 5 q11EdgeS001G028082F03LogP5 q11EdgeS001G028082F03LogP6 q11EdgeS001G028082F03LogP5_exact hBridge19
def q11EdgeS001G028082F03LogPositive : QI := ⟨((3903374555045 : Rat) / 1099511627776), ((3903374555047 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082F03LogPositive_exact : logPos q11EdgeS001G028082F03LogArgument q11EdgeS001G028082F03LogK = q11EdgeS001G028082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082F03LogArgument q11EdgeS001G028082F03LogK q11EdgeS001G028082F03LogDown q11EdgeS001G028082F03LogUp q11EdgeS001G028082F03LogY q11EdgeS001G028082F03LogH0 q11EdgeS001G028082F03LogP6 q11EdgeS001G028082F03LogPositive
    q11EdgeS001G028082F03LogDown_exact q11EdgeS001G028082F03LogUp_exact q11EdgeS001G028082F03LogY_exact q11EdgeS001G028082F03LogH0_exact q11EdgeS001G028082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F03LogDown = N3.frac (1196294282087) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082F03LogUp = N3.frac (149536785261) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G028082F03LogY = N3.frac (96782654311) (2295805909863) := rfl
  have hBridge7 : q11EdgeS001G028082F03LogH0 = N3.frac (2763674130023326243489770970349550661977165389698449431136225511894362679387733270144982241953140305505809404426366594055444) (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095) := rfl
  have hBridge8 : q11EdgeS001G028082F03LogP6 = N3.frac (675414444164055207229869480311060381179105830861625868104082048125172114835228560647006586645383553374969515140419072492749386044321) (21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196294282087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196294282086 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2295805909863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295805909862 rfl
  have hInt15 : (0 : Int) * 2295805909863 ≤ (96782654311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96782654311 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G028082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96782654311 : Int) * (2763674130023326243489770970349550661977165389698449431136225511894362679387733270144982241953140305505809404426366594055444 : Int) * (6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985 : Int) = (267475717954301250190044718087903592552317209686858631826371913667011121948842714218315393174184539648649681590849831326226504219619084 : Int) * 2295805909863 * 2762036196562113641146783591550400112585381369989562897103821131760097850019955123690926797839461951837223537333963911339095 := rfl
  have hBridge21 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0) = N3.frac (267475717954301250190044718087903592552317209686858631826371913667011121948842714218315393174184539648649681590849831326226504219619084) (6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (267475717954301250190044718087903592552317209686858631826371913667011121948842714218315393174184539648649681590849831326226504219619084 : Int) * (6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985 : Int) = (534951435908602500380089436175807185104634419373717263652743827334022243897685428436630786348369079297299363181699662652453008439238168 : Int) * 1 * 6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0)) = N3.frac (534951435908602500380089436175807185104634419373717263652743827334022243897685428436630786348369079297299363181699662652453008439238168) (6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49221767380922741137925203699652277838531825695400706902950639107508141576709649359266962897184512276243604523833980689183769793672822191521153474448266223919303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96782654311 : Int) * (675414444164055207229869480311060381179105830861625868104082048125172114835228560647006586645383553374969515140419072492749386044321 : Int) * (49221767380922741137925203699652277838531825695400706902950639107508141576709649359266962897184512276243604523833980689183769793672822191521153474448266223919303 : Int) = (65368402666185966493247925826594577621505290204365171668132653831679398447474720509773336972240225590294491943998459716737012883485007067717831 : Int) * 2295805909863 * 21439864393353705827778212051931642988777941069444883879345265819521495610220854539862744742714643637273113693718297495463445579574849267603334910881 := rfl
  have hBridge31 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) = N3.frac (65368402666185966493247925826594577621505290204365171668132653831679398447474720509773336972240225590294491943998459716737012883485007067717831) (49221767380922741137925203699652277838531825695400706902950639107508141576709649359266962897184512276243604523833980689183769793672822191521153474448266223919303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2295805909863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (96782654311 : Int) * (96782654311 : Int) * (5270724775761877280678769 : Int) = (9366882175482526884721 : Int) * 2295805909863 * 2295805909863 := rfl
  have hBridge36 : (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) = N3.frac (9366882175482526884721) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G028082F03LogY ^ 2) = (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogY) := pow_two q11EdgeS001G028082F03LogY
  have hBridge38 : (q11EdgeS001G028082F03LogY ^ 2) = N3.frac (9366882175482526884721) (5270724775761877280678769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5270724775761877280678769 - (9366882175482526884721 : Int) * 1) * (5270724775761877280678769 : Int) = (5261357893586394753794048 : Int) * 1 * 5270724775761877280678769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2)) = N3.frac (5261357893586394753794048) (5270724775761877280678769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49221767380922741137925203699652277838531825695400706902950639107508141576709649359266962897184512276243604523833980689183769793672822191521153474448266223919303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5270724775761877280678769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49134292789639520969906394054915487311859940772797449846339039914974303288092774221922746107394484722507446145018215244948353092850279156634829460737781164670976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5261357893586394753794048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (65368402666185966493247925826594577621505290204365171668132653831679398447474720509773336972240225590294491943998459716737012883485007067717831 : Int) * 5270724775761877280678769 * (49134292789639520969906394054915487311859940772797449846339039914974303288092774221922746107394484722507446145018215244948353092850279156634829460737781164670976 : Int) = (65368402666185966493247925826594577621505290204365171668132653831679398447474720509773336972240225590294491943998459716737012883485007067717831 : Int) * 49221767380922741137925203699652277838531825695400706902950639107508141576709649359266962897184512276243604523833980689183769793672822191521153474448266223919303 * (5261357893586394753794048 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2))) = N3.frac (65368402666185966493247925826594577621505290204365171668132653831679398447474720509773336972240225590294491943998459716737012883485007067717831) (49134292789639520969906394054915487311859940772797449846339039914974303288092774221922746107394484722507446145018215244948353092850279156634829460737781164670976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49134292789639520969906394054915487311859940772797449846339039914974303288092774221922746107394484722507446145018215244948353092850279156634829460737781164670976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24567146394819760484953197027457743655929970386398724923169519957487151644046387110961373053697242361253723072509107622474176546425139578317414730368890582335488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (65368402666185966493247925826594577621505290204365171668132653831679398447474720509773336972240225590294491943998459716737012883485007067717831 : Int) * (24567146394819760484953197027457743655929970386398724923169519957487151644046387110961373053697242361253723072509107622474176546425139578317414730368890582335488 : Int) = (65368402666185966493247925826594577621505290204365171668132653831679398447474720509773336972240225590294491943998459716737012883485007067717831 : Int) * 1 * 49134292789639520969906394054915487311859940772797449846339039914974303288092774221922746107394484722507446145018215244948353092850279156634829460737781164670976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2)))) = N3.frac (65368402666185966493247925826594577621505290204365171668132653831679398447474720509773336972240225590294491943998459716737012883485007067717831) (24567146394819760484953197027457743655929970386398724923169519957487151644046387110961373053697242361253723072509107622474176546425139578317414730368890582335488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G028082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G028082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G028082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G028082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((149536785261 : Int) * 1099511627776 - (1196294282087 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G028082F03LogUp - q11EdgeS001G028082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196294282087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196294282087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196294282087 : Int) = (1 : Int) * 1099511627776 * (1196294282087 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G028082F03LogUp - q11EdgeS001G028082F03LogDown) / q11EdgeS001G028082F03LogDown) = N3.frac (1) (1196294282087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24567146394819760484953197027457743655929970386398724923169519957487151644046387110961373053697242361253723072509107622474176546425139578317414730368890582335488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((534951435908602500380089436175807185104634419373717263652743827334022243897685428436630786348369079297299363181699662652453008439238168 : Int) * 24567146394819760484953197027457743655929970386398724923169519957487151644046387110961373053697242361253723072509107622474176546425139578317414730368890582335488 - (65368402666185966493247925826594577621505290204365171668132653831679398447474720509773336972240225590294491943998459716737012883485007067717831 : Int) * 6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985) * (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 : Int) = (113990123880125631759529370258506426510991737541793279503420452603803580634549774336706819232654095745789014062465856915378748944248975895603926373171165334893887 : Int) * 6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985 * 24567146394819760484953197027457743655929970386398724923169519957487151644046387110961373053697242361253723072509107622474176546425139578317414730368890582335488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2))))) = N3.frac (113990123880125631759529370258506426510991737541793279503420452603803580634549774336706819232654095745789014062465856915378748944248975895603926373171165334893887) (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G028082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((113990123880125631759529370258506426510991737541793279503420452603803580634549774336706819232654095745789014062465856915378748944248975895603926373171165334893887 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840) * (25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000 : Int) = (91493003746464341653800144393537796589256768865624198761456810741100389104385269205348407290276151336131605112431480748399361205053017385957582274971488379864364963916646752003 : Int) * 1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2))))) + ((q11EdgeS001G028082F03LogK : Rat) * L2.lo)) = N3.frac (91493003746464341653800144393537796589256768865624198761456810741100389104385269205348407290276151336131605112431480748399361205053017385957582274971488379864364963916646752003) (25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24567146394819760484953197027457743655929970386398724923169519957487151644046387110961373053697242361253723072509107622474176546425139578317414730368890582335488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((534951435908602500380089436175807185104634419373717263652743827334022243897685428436630786348369079297299363181699662652453008439238168 : Int) * 24567146394819760484953197027457743655929970386398724923169519957487151644046387110961373053697242361253723072509107622474176546425139578317414730368890582335488 + (65368402666185966493247925826594577621505290204365171668132653831679398447474720509773336972240225590294491943998459716737012883485007067717831 : Int) * 6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985) * (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 : Int) = (113990123880125638950053663538962740768263578467196817869002375083972464129141695821440648454873351820856081008890671847772862784079544736675343556521942783855297 : Int) * 6341099023322823220507395378135325289295779113401737889799104320974497851202973185451676903911555008944026867600720366764257259197993985 * 24567146394819760484953197027457743655929970386398724923169519957487151644046387110961373053697242361253723072509107622474176546425139578317414730368890582335488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2))))) = N3.frac (113990123880125638950053663538962740768263578467196817869002375083972464129141695821440648454873351820856081008890671847772862784079544736675343556521942783855297) (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196294282087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((113990123880125638950053663538962740768263578467196817869002375083972464129141695821440648454873351820856081008890671847772862784079544736675343556521942783855297 : Int) * 1196294282087 + (1 : Int) * 1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840) * (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 : Int) = (113990123881255121111715305484859681022314832136044237221678177965634594105749899681816232491352262038350277090776616789423870114826313341792202092306778306087617 : Int) * 1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 * 1196294282087 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2))))) + ((q11EdgeS001G028082F03LogUp - q11EdgeS001G028082F03LogDown) / q11EdgeS001G028082F03LogDown)) = N3.frac (113990123881255121111715305484859681022314832136044237221678177965634594105749899681816232491352262038350277090776616789423870114826313341792202092306778306087617) (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G028082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((113990123881255121111715305484859681022314832136044237221678177965634594105749899681816232491352262038350277090776616789423870114826313341792202092306778306087617 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840) * (25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000 : Int) = (91493003746485884953645685403153288239736757417275234780279260753652472364445994290290621873879264944455191397413732898427397227535266494126540448139718939313198792858973200637 : Int) * 1351193051715086826672425836510175901076148371251929870774323597661793340422551291102875517953348329868954768988000919236079710053382676807457810170288982028451840 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2))))) + ((q11EdgeS001G028082F03LogUp - q11EdgeS001G028082F03LogDown) / q11EdgeS001G028082F03LogDown)) + ((q11EdgeS001G028082F03LogK : Rat) * L2.hi)) = N3.frac (91493003746485884953645685403153288239736757417275234780279260753652472364445994290290621873879264944455191397413732898427397227535266494126540448139718939313198792858973200637) (25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903374555045 : Int) * 25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000 ≤ (91493003746464341653800144393537796589256768865624198761456810741100389104385269205348407290276151336131605112431480748399361205053017385957582274971488379864364963916646752003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7726466223947012787652386243723200484604673255276097113516352350006527182750405404901543524162540677107735207699605695573812833853091036240567953024988116535774678401918435328 rfl
  have hInt114 : (91493003746464341653800144393537796589256768865624198761456810741100389104385269205348407290276151336131605112431480748399361205053017385957582274971488379864364963916646752003 : Int) * 1099511627776 < ((3903374555045 : Int)+1) * 25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18045495974598191883681419536881656027010095178331574066719006797290251313468300556380719620394426674213576151477047579650485835072817563755194112295770360264225321598081564671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2))))) + ((q11EdgeS001G028082F03LogK : Rat) * L2.lo))) = N3.frac (3903374555045) 1099511627776 := root129_rdn_cert (3903374555045 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903374555047 : Int)-1) * 25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000 < (91493003746485884953645685403153288239736757417275234780279260753652472364445994290290621873879264944455191397413732898427397227535266494126540448139718939313198792858973200637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5641612706239052974010272948907408112665170193947013966813690451958315438181923159364763009328832060611108596324603536171763153302682250505275396958650285047868640348510093311 rfl
  have hInt118 : (91493003746485884953645685403153288239736757417275234780279260753652472364445994290290621873879264944455191397413732898427397227535266494126540448139718939313198792858973200637 : Int) * 1099511627776 ≤ (3903374555047 : Int) * 25771962198545204671333805780604856511614768433607671180235359147296778496218705961282263144556967351321311359176653275224298668925908599995762065320758476800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20130349492306151697323532831697448398949598239660657213421668695338463058036782801917500135228135290710202762852049739052535515623226349490486668362108191752131359651489906688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2))))) + ((q11EdgeS001G028082F03LogUp - q11EdgeS001G028082F03LogDown) / q11EdgeS001G028082F03LogDown)) + ((q11EdgeS001G028082F03LogK : Rat) * L2.hi))) = N3.frac (3903374555047) 1099511627776 := root129_rup_cert (3903374555047 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G028082F03LogPositive.lo = N3.frac (3903374555045) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G028082F03LogPositive.hi = N3.frac (3903374555047) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903374555045 : Int) * 1099511627776 = (3903374555045 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2))))) + ((q11EdgeS001G028082F03LogK : Rat) * L2.lo))) = q11EdgeS001G028082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903374555047 : Int) * 1099511627776 = (3903374555047 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082F03LogY * q11EdgeS001G028082F03LogP6) / ((1 : Rat) - (q11EdgeS001G028082F03LogY ^ 2))))) + ((q11EdgeS001G028082F03LogUp - q11EdgeS001G028082F03LogDown) / q11EdgeS001G028082F03LogDown)) + ((q11EdgeS001G028082F03LogK : Rat) * L2.hi))) = q11EdgeS001G028082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G028082F03LogValue : QI := ⟨((3903374555045 : Rat) / 1099511627776), ((3903374555047 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082F03LogValue_exact : logI q11EdgeS001G028082F03LogArgument = q11EdgeS001G028082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082F03LogArgument q11EdgeS001G028082F03LogK q11EdgeS001G028082F03LogPositive q11EdgeS001G028082F03LogValue q11EdgeS001G028082F03LogK_exact q11EdgeS001G028082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F03LogArgument = N3.frac (875239447532888890689559268936393633822169561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (875239447532888890689559268936393633822169561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 875239447532888890689559268936393633822169560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082F03LogPositive.lo = N3.frac (3903374555045) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G028082F03LogPositive.hi = N3.frac (3903374555047) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G028082F03LogValue.lo = N3.frac (3903374555045) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G028082F03LogValue.hi = N3.frac (3903374555047) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3903374555045 : Int) * 1099511627776 = (3903374555045 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G028082F03LogPositive.lo = q11EdgeS001G028082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3903374555047 : Int) * 1099511627776 = (3903374555047 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G028082F03LogPositive.hi = q11EdgeS001G028082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082F03AtanMagnitude : Rat := ((9859439325876227345527 : Rat) / 200707954550000000000)
def q11EdgeS001G028082F03AtanReduced : Rat := ((200707954550000000000 : Rat) / 9859439325876227345527)
def q11EdgeS001G028082F03AtanRatio : Rat := ((200707954550000000000 : Rat) / 9859439325876227345527)
def q11EdgeS001G028082F03AtanDown : Rat := ((22382685517 : Rat) / 1099511627776)
def q11EdgeS001G028082F03AtanUp : Rat := ((11191342759 : Rat) / 549755813888)
def q11EdgeS001G028082F03AtanIndex : Nat := 0
theorem q11EdgeS001G028082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082F03AtanArgument = q11EdgeS001G028082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082F03AtanArgument = N3.frac (9859439325876227345527) (200707954550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt5 : (0 : Int) * 200707954550000000000 ≤ (9859439325876227345527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9859439325876227345527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082F03AtanMagnitude = N3.frac (9859439325876227345527) (200707954550000000000) := rfl
  have hInt8 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9859439325876227345527 : Int) * 200707954550000000000 = (9859439325876227345527 : Int) * 200707954550000000000 := rfl
  have hBridge11 : q11EdgeS001G028082F03AtanArgument = q11EdgeS001G028082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082F03AtanMagnitude = q11EdgeS001G028082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G028082F03AtanMagnitude = N3.frac (9859439325876227345527) (200707954550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt5 : (1 : Int) * 200707954550000000000 < (9859439325876227345527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9658731371326227345526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200707954550000000000 * (9859439325876227345527 : Int) = (200707954550000000000 : Int) * 1 * (9859439325876227345527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082F03AtanMagnitude) = N3.frac (200707954550000000000) (9859439325876227345527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082F03AtanReduced = N3.frac (200707954550000000000) (9859439325876227345527) := rfl
  have hInt14 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200707954550000000000 : Int) * 9859439325876227345527 = (200707954550000000000 : Int) * 9859439325876227345527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082F03AtanMagnitude) = q11EdgeS001G028082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082F03AtanIndex_exact : atIdx q11EdgeS001G028082F03AtanReduced = q11EdgeS001G028082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G028082F03AtanReduced = N3.frac (200707954550000000000) (9859439325876227345527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9859439325876227345527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9859439325876227345526 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (200707954550000000000 : Int) * 8 < (1 : Int) * 9859439325876227345527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8253775689476227345526 rfl
  have hBridge13 : q11EdgeS001G028082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082F03AtanIndex]
theorem q11EdgeS001G028082F03AtanRatio_exact : (q11EdgeS001G028082F03AtanReduced - (q11EdgeS001G028082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082F03AtanReduced * ((q11EdgeS001G028082F03AtanIndex : Rat) / 4)) = q11EdgeS001G028082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G028082F03AtanReduced = N3.frac (200707954550000000000) (9859439325876227345527) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200707954550000000000 : Int) * 1 - (0 : Int) * 9859439325876227345527) * (9859439325876227345527 : Int) = (200707954550000000000 : Int) * 9859439325876227345527 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082F03AtanReduced - ((q11EdgeS001G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (200707954550000000000) (9859439325876227345527) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200707954550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9859439325876227345527 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082F03AtanReduced * ((q11EdgeS001G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082F03AtanReduced * ((q11EdgeS001G028082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (200707954550000000000 : Int) * 1 * (9859439325876227345527 : Int) = (200707954550000000000 : Int) * 9859439325876227345527 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082F03AtanReduced - ((q11EdgeS001G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082F03AtanReduced * ((q11EdgeS001G028082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (200707954550000000000) (9859439325876227345527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082F03AtanRatio = N3.frac (200707954550000000000) (9859439325876227345527) := rfl
  have hInt35 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9859439325876227345527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200707954550000000000 : Int) * 9859439325876227345527 = (200707954550000000000 : Int) * 9859439325876227345527 := rfl
  have hBridge38 : ((q11EdgeS001G028082F03AtanReduced - ((q11EdgeS001G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082F03AtanReduced * ((q11EdgeS001G028082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082F03AtanDown_exact : rdn q11EdgeS001G028082F03AtanRatio = q11EdgeS001G028082F03AtanDown := by
  have hBridge1 : q11EdgeS001G028082F03AtanRatio = N3.frac (200707954550000000000) (9859439325876227345527) := rfl
  have hInt2 : 0 < (9859439325876227345527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22382685517 : Int) * 9859439325876227345527 ≤ (200707954550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9831848439473462367541 rfl
  have hInt4 : (200707954550000000000 : Int) * 1099511627776 < ((22382685517 : Int)+1) * 9859439325876227345527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27590886402764977985 rfl
  have hBridge5 : (rdn q11EdgeS001G028082F03AtanRatio) = N3.frac (22382685517) 1099511627776 := root129_rdn_cert (22382685517 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22382685517 : Int) * 1099511627776 = (22382685517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082F03AtanRatio) = q11EdgeS001G028082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082F03AtanUp_exact : rup q11EdgeS001G028082F03AtanRatio = q11EdgeS001G028082F03AtanUp := by
  have hBridge1 : q11EdgeS001G028082F03AtanRatio = N3.frac (200707954550000000000) (9859439325876227345527) := rfl
  have hInt2 : 0 < (9859439325876227345527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22382685518 : Int)-1) * 9859439325876227345527 < (200707954550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9831848439473462367540 rfl
  have hInt4 : (200707954550000000000 : Int) * 1099511627776 ≤ (22382685518 : Int) * 9859439325876227345527 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27590886402764977986 rfl
  have hBridge5 : (rup q11EdgeS001G028082F03AtanRatio) = N3.frac (22382685518) 1099511627776 := root129_rup_cert (22382685518 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082F03AtanUp = N3.frac (11191342759) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22382685518 : Int) * 549755813888 = (11191342759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082F03AtanRatio) = q11EdgeS001G028082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082F03AtanH0 : Rat := ((8946260173180734181672085248965911919927061156026497617918186791407421404786503371679901849657149859700688697317969780008493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G028082F03AtanH1 : Rat := ((2466451789913758837924824656153237443592546976232780645022707589953370181303018764904036764479815323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G028082F03AtanH2 : Rat := ((1224062698704200730551047286806860821379074002044245238393034347389411086813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G028082F03AtanH3 : Rat := ((144642042609032340420827001422584957389405279615919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G028082F03AtanH4 : Rat := ((13293675154262344627752335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G028082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082F03AtanP1 : Rat := ((500984610952921557289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G028082F03AtanP2 : Rat := ((250985580411650170386104138926092909029521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G028082F03AtanP3 : Rat := ((125739913357323770210269145501883021325100915620521360993728569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G028082F03AtanP4 : Rat := ((62993761574572913712366205276440580815659063585813362892299320670556658534049489441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G028082F03AtanP5 : Rat := ((31558905134898510471887425167463753117187644877237401850467789424439719897887593969073154319513082085449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G028082F03AtanP6 : Rat := ((15810525811107288685822744881263452490226547800532356311917252001869113753022878969836472384713591536590477200964148846787761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G028082F03AtanH6_exact : hsum (-q11EdgeS001G028082F03AtanDown ^ 2) 6 0 = q11EdgeS001G028082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge8 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (-500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082F03AtanH5_exact : hsum (-q11EdgeS001G028082F03AtanDown ^ 2) 5 1 = q11EdgeS001G028082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge8 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (-500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-500984610952921557289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH6)) = q11EdgeS001G028082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F03AtanDown ^ 2) 5 0 q11EdgeS001G028082F03AtanH6 q11EdgeS001G028082F03AtanH5 q11EdgeS001G028082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2ad3191b35d85694 : q11EdgeS001G028082F03AtanH4 = N3.frac (13293675154262344627752335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanH4_exact : hsum (-q11EdgeS001G028082F03AtanDown ^ 2) 4 2 = q11EdgeS001G028082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge8 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (-500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F03AtanH4 = N3.frac (13293675154262344627752335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2ad3191b35d85694
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-500984610952921557289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-500984610952921557289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH5) = N3.frac (-500984610952921557289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-500984610952921557289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293675154262344627752335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH5)) = N3.frac (13293675154262344627752335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293675154262344627752335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293675154262344627752335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH5)) = q11EdgeS001G028082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F03AtanDown ^ 2) 4 1 q11EdgeS001G028082F03AtanH5 q11EdgeS001G028082F03AtanH4 q11EdgeS001G028082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5018c28738d69424 : q11EdgeS001G028082F03AtanH3 = N3.frac (144642042609032340420827001422584957389405279615919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanH3_exact : hsum (-q11EdgeS001G028082F03AtanDown ^ 2) 3 3 = q11EdgeS001G028082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge8 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (-500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F03AtanH3 = N3.frac (144642042609032340420827001422584957389405279615919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5018c28738d69424
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F03AtanH4 = N3.frac (13293675154262344627752335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2ad3191b35d85694
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-500984610952921557289 : Int) * (13293675154262344627752335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6659926675292640191113859475294508076006019815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH4) = N3.frac (-6659926675292640191113859475294508076006019815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6659926675292640191113859475294508076006019815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144642042609032340420827001422584957389405279615919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH4)) = N3.frac (144642042609032340420827001422584957389405279615919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144642042609032340420827001422584957389405279615919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144642042609032340420827001422584957389405279615919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH4)) = q11EdgeS001G028082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F03AtanDown ^ 2) 3 2 q11EdgeS001G028082F03AtanH4 q11EdgeS001G028082F03AtanH3 q11EdgeS001G028082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a809e8aaafc441e6 : q11EdgeS001G028082F03AtanH2 = N3.frac (1224062698704200730551047286806860821379074002044245238393034347389411086813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanH2_exact : hsum (-q11EdgeS001G028082F03AtanDown ^ 2) 2 4 = q11EdgeS001G028082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge8 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (-500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F03AtanH2 = N3.frac (1224062698704200730551047286806860821379074002044245238393034347389411086813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a809e8aaafc441e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F03AtanH3 = N3.frac (144642042609032340420827001422584957389405279615919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5018c28738d69424
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-500984610952921557289 : Int) * (144642042609032340420827001422584957389405279615919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-72463437443921970035576241596342017874467698111739917047750021274883591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH3) = N3.frac (-72463437443921970035576241596342017874467698111739917047750021274883591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-72463437443921970035576241596342017874467698111739917047750021274883591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224062698704200730551047286806860821379074002044245238393034347389411086813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH3)) = N3.frac (1224062698704200730551047286806860821379074002044245238393034347389411086813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224062698704200730551047286806860821379074002044245238393034347389411086813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224062698704200730551047286806860821379074002044245238393034347389411086813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH3)) = q11EdgeS001G028082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F03AtanDown ^ 2) 2 3 q11EdgeS001G028082F03AtanH3 q11EdgeS001G028082F03AtanH2 q11EdgeS001G028082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7fcad1ea5ccee88d : q11EdgeS001G028082F03AtanH1 = N3.frac (2466451789913758837924824656153237443592546976232780645022707589953370181303018764904036764479815323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanH1_exact : hsum (-q11EdgeS001G028082F03AtanDown ^ 2) 1 5 = q11EdgeS001G028082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge8 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (-500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F03AtanH1 = N3.frac (2466451789913758837924824656153237443592546976232780645022707589953370181303018764904036764479815323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7fcad1ea5ccee88d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F03AtanH2 = N3.frac (1224062698704200730551047286806860821379074002044245238393034347389411086813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a809e8aaafc441e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-500984610952921557289 : Int) * (1224062698704200730551047286806860821379074002044245238393034347389411086813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-613236574892307241425414472595248773576747089153304266125467081293601973621070372484445931929957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH2) = N3.frac (-613236574892307241425414472595248773576747089153304266125467081293601973621070372484445931929957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-613236574892307241425414472595248773576747089153304266125467081293601973621070372484445931929957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466451789913758837924824656153237443592546976232780645022707589953370181303018764904036764479815323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH2)) = N3.frac (2466451789913758837924824656153237443592546976232780645022707589953370181303018764904036764479815323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466451789913758837924824656153237443592546976232780645022707589953370181303018764904036764479815323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466451789913758837924824656153237443592546976232780645022707589953370181303018764904036764479815323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH2)) = q11EdgeS001G028082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F03AtanDown ^ 2) 1 4 q11EdgeS001G028082F03AtanH2 q11EdgeS001G028082F03AtanH1 q11EdgeS001G028082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a96d5486f7346db : q11EdgeS001G028082F03AtanH0 = N3.frac (8946260173180734181672085248965911919927061156026497617918186791407421404786503371679901849657149859700688697317969780008493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanH0_exact : hsum (-q11EdgeS001G028082F03AtanDown ^ 2) 0 6 = q11EdgeS001G028082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge8 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (-500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F03AtanH0 = N3.frac (8946260173180734181672085248965911919927061156026497617918186791407421404786503371679901849657149859700688697317969780008493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a96d5486f7346db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F03AtanH1 = N3.frac (2466451789913758837924824656153237443592546976232780645022707589953370181303018764904036764479815323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7fcad1ea5ccee88d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-500984610952921557289 : Int) * (2466451789913758837924824656153237443592546976232780645022707589953370181303018764904036764479815323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1235654390404081485674682024524224625369416126761854040047879005922605501851367711819299458527726224715793567600284539347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH1) = N3.frac (-1235654390404081485674682024524224625369416126761854040047879005922605501851367711819299458527726224715793567600284539347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1235654390404081485674682024524224625369416126761854040047879005922605501851367711819299458527726224715793567600284539347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946260173180734181672085248965911919927061156026497617918186791407421404786503371679901849657149859700688697317969780008493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH1)) = N3.frac (8946260173180734181672085248965911919927061156026497617918186791407421404786503371679901849657149859700688697317969780008493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946260173180734181672085248965911919927061156026497617918186791407421404786503371679901849657149859700688697317969780008493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946260173180734181672085248965911919927061156026497617918186791407421404786503371679901849657149859700688697317969780008493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082F03AtanDown ^ 2)) * q11EdgeS001G028082F03AtanH1)) = q11EdgeS001G028082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F03AtanDown ^ 2) 0 5 q11EdgeS001G028082F03AtanH1 q11EdgeS001G028082F03AtanH0 q11EdgeS001G028082F03AtanH1_exact hBridge33
theorem q11EdgeS001G028082F03AtanP0_exact : (q11EdgeS001G028082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G028082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9ca4660b55d01c92 : q11EdgeS001G028082F03AtanP1 = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanP1_exact : (q11EdgeS001G028082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G028082F03AtanP1 = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ca4660b55d01c92
  have hBridge2 : q11EdgeS001G028082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge10 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (500984610952921557289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F03AtanP0 * (q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (500984610952921557289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (500984610952921557289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F03AtanP0 * (q11EdgeS001G028082F03AtanDown ^ 2)) = q11EdgeS001G028082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03AtanDown ^ 2) 0 q11EdgeS001G028082F03AtanP0 q11EdgeS001G028082F03AtanP1 q11EdgeS001G028082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_76614e1995d86b57 : q11EdgeS001G028082F03AtanP2 = N3.frac (250985580411650170386104138926092909029521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanP2_exact : (q11EdgeS001G028082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G028082F03AtanP2 = N3.frac (250985580411650170386104138926092909029521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76614e1995d86b57
  have hBridge2 : q11EdgeS001G028082F03AtanP1 = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ca4660b55d01c92
  have hBridge3 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge10 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (500984610952921557289 : Int) * (500984610952921557289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (250985580411650170386104138926092909029521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F03AtanP1 * (q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (250985580411650170386104138926092909029521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250985580411650170386104138926092909029521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (250985580411650170386104138926092909029521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F03AtanP1 * (q11EdgeS001G028082F03AtanDown ^ 2)) = q11EdgeS001G028082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03AtanDown ^ 2) 1 q11EdgeS001G028082F03AtanP1 q11EdgeS001G028082F03AtanP2 q11EdgeS001G028082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_056a8fc4ed386fe4 : q11EdgeS001G028082F03AtanP3 = N3.frac (125739913357323770210269145501883021325100915620521360993728569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanP3_exact : (q11EdgeS001G028082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G028082F03AtanP3 = N3.frac (125739913357323770210269145501883021325100915620521360993728569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_056a8fc4ed386fe4
  have hBridge2 : q11EdgeS001G028082F03AtanP2 = N3.frac (250985580411650170386104138926092909029521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76614e1995d86b57
  have hBridge3 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge10 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250985580411650170386104138926092909029521 : Int) * (500984610952921557289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (125739913357323770210269145501883021325100915620521360993728569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F03AtanP2 * (q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (125739913357323770210269145501883021325100915620521360993728569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125739913357323770210269145501883021325100915620521360993728569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (125739913357323770210269145501883021325100915620521360993728569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F03AtanP2 * (q11EdgeS001G028082F03AtanDown ^ 2)) = q11EdgeS001G028082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03AtanDown ^ 2) 2 q11EdgeS001G028082F03AtanP2 q11EdgeS001G028082F03AtanP3 q11EdgeS001G028082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_151ebe4386aedc1a : q11EdgeS001G028082F03AtanP4 = N3.frac (62993761574572913712366205276440580815659063585813362892299320670556658534049489441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanP4_exact : (q11EdgeS001G028082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G028082F03AtanP4 = N3.frac (62993761574572913712366205276440580815659063585813362892299320670556658534049489441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_151ebe4386aedc1a
  have hBridge2 : q11EdgeS001G028082F03AtanP3 = N3.frac (125739913357323770210269145501883021325100915620521360993728569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_056a8fc4ed386fe4
  have hBridge3 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge10 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125739913357323770210269145501883021325100915620521360993728569 : Int) * (500984610952921557289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (62993761574572913712366205276440580815659063585813362892299320670556658534049489441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F03AtanP3 * (q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (62993761574572913712366205276440580815659063585813362892299320670556658534049489441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62993761574572913712366205276440580815659063585813362892299320670556658534049489441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (62993761574572913712366205276440580815659063585813362892299320670556658534049489441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F03AtanP3 * (q11EdgeS001G028082F03AtanDown ^ 2)) = q11EdgeS001G028082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03AtanDown ^ 2) 3 q11EdgeS001G028082F03AtanP3 q11EdgeS001G028082F03AtanP4 q11EdgeS001G028082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8f524603c95be416 : q11EdgeS001G028082F03AtanP5 = N3.frac (31558905134898510471887425167463753117187644877237401850467789424439719897887593969073154319513082085449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanP5_exact : (q11EdgeS001G028082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G028082F03AtanP5 = N3.frac (31558905134898510471887425167463753117187644877237401850467789424439719897887593969073154319513082085449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f524603c95be416
  have hBridge2 : q11EdgeS001G028082F03AtanP4 = N3.frac (62993761574572913712366205276440580815659063585813362892299320670556658534049489441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_151ebe4386aedc1a
  have hBridge3 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge10 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62993761574572913712366205276440580815659063585813362892299320670556658534049489441 : Int) * (500984610952921557289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (31558905134898510471887425167463753117187644877237401850467789424439719897887593969073154319513082085449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F03AtanP4 * (q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (31558905134898510471887425167463753117187644877237401850467789424439719897887593969073154319513082085449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31558905134898510471887425167463753117187644877237401850467789424439719897887593969073154319513082085449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (31558905134898510471887425167463753117187644877237401850467789424439719897887593969073154319513082085449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F03AtanP4 * (q11EdgeS001G028082F03AtanDown ^ 2)) = q11EdgeS001G028082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03AtanDown ^ 2) 4 q11EdgeS001G028082F03AtanP4 q11EdgeS001G028082F03AtanP5 q11EdgeS001G028082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f237d132963e2677 : q11EdgeS001G028082F03AtanP6 = N3.frac (15810525811107288685822744881263452490226547800532356311917252001869113753022878969836472384713591536590477200964148846787761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanP6_exact : (q11EdgeS001G028082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G028082F03AtanP6 = N3.frac (15810525811107288685822744881263452490226547800532356311917252001869113753022878969836472384713591536590477200964148846787761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f237d132963e2677
  have hBridge2 : q11EdgeS001G028082F03AtanP5 = N3.frac (31558905134898510471887425167463753117187644877237401850467789424439719897887593969073154319513082085449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f524603c95be416
  have hBridge3 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22382685517 : Int) * (22382685517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (500984610952921557289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F03AtanDown ^ 2) = (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanDown) := pow_two q11EdgeS001G028082F03AtanDown
  have hBridge10 : (q11EdgeS001G028082F03AtanDown ^ 2) = N3.frac (500984610952921557289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31558905134898510471887425167463753117187644877237401850467789424439719897887593969073154319513082085449 : Int) * (500984610952921557289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15810525811107288685822744881263452490226547800532356311917252001869113753022878969836472384713591536590477200964148846787761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F03AtanP5 * (q11EdgeS001G028082F03AtanDown ^ 2)) = N3.frac (15810525811107288685822744881263452490226547800532356311917252001869113753022878969836472384713591536590477200964148846787761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15810525811107288685822744881263452490226547800532356311917252001869113753022878969836472384713591536590477200964148846787761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15810525811107288685822744881263452490226547800532356311917252001869113753022878969836472384713591536590477200964148846787761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F03AtanP5 * (q11EdgeS001G028082F03AtanDown ^ 2)) = q11EdgeS001G028082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F03AtanDown ^ 2) 5 q11EdgeS001G028082F03AtanP5 q11EdgeS001G028082F03AtanP6 q11EdgeS001G028082F03AtanP5_exact hBridge19
def q11EdgeS001G028082F03AtanSeries : QI := ⟨((3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523 : Rat) / (45045 * 2 ^ 520)), ((3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G028082F03AtanShifted : QI := ⟨((3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523 : Rat) / (45045 * 2 ^ 520)), ((3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G028082F03AtanPositive : QI := ⟨((4572250337064369068240293139052165770379968378659016289052256118442066190033986772487960396673861563553262372311500685218186243375200621100885860768782489166472157133685061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4572250337067051165946601471476553990679816315437934068472340285517850503621804754943826239918969987678727674130704769456850387653167485403202249764317105723930529111699687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G028082F03AtanValue : QI := ⟨((852364615861 : Rat) / 549755813888), ((426182307931 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2a0123f6653d5198 : q11EdgeS001G028082F03AtanSeries.lo = N3.frac (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40ded1f3a3bd21ee : q11EdgeS001G028082F03AtanSeries.hi = N3.frac (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanSeries_exact : atser q11EdgeS001G028082F03AtanRatio = q11EdgeS001G028082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082F03AtanRatio q11EdgeS001G028082F03AtanDown q11EdgeS001G028082F03AtanUp q11EdgeS001G028082F03AtanH0 q11EdgeS001G028082F03AtanP6 q11EdgeS001G028082F03AtanSeries
    q11EdgeS001G028082F03AtanDown_exact q11EdgeS001G028082F03AtanUp_exact q11EdgeS001G028082F03AtanH0_exact q11EdgeS001G028082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F03AtanDown = N3.frac (22382685517) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082F03AtanUp = N3.frac (11191342759) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082F03AtanH0 = N3.frac (8946260173180734181672085248965911919927061156026497617918186791407421404786503371679901849657149859700688697317969780008493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a96d5486f7346db
  have hBridge7 : q11EdgeS001G028082F03AtanP6 = N3.frac (15810525811107288685822744881263452490226547800532356311917252001869113753022878969836472384713591536590477200964148846787761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f237d132963e2677
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22382685517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22382685517 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22382685517 : Int) * (8946260173180734181672085248965911919927061156026497617918186791407421404786503371679901849657149859700688697317969780008493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (200241328009566330791538629345218655956849095433367565500812399186935591123230663494371407090302599580221186860384518938839772408095881 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanH0) = N3.frac (200241328009566330791538629345218655956849095433367565500812399186935591123230663494371407090302599580221186860384518938839772408095881) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22382685517 : Int) * (15810525811107288685822744881263452490226547800532356311917252001869113753022878969836472384713591536590477200964148846787761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (353882027088425788201302715083041362714411335503883776512633810884675069329410708087802690303699357479097449606138952829228670107557437 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanP6) = N3.frac (353882027088425788201302715083041362714411335503883776512633810884675069329410708087802690303699357479097449606138952829228670107557437) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (353882027088425788201302715083041362714411335503883776512633810884675069329410708087802690303699357479097449606138952829228670107557437 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (353882027088425788201302715083041362714411335503883776512633810884675069329410708087802690303699357479097449606138952829228670107557437 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanP6) / (13 : Rat)) = N3.frac (353882027088425788201302715083041362714411335503883776512633810884675069329410708087802690303699357479097449606138952829228670107557437) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((200241328009566330791538629345218655956849095433367565500812399186935591123230663494371407090302599580221186860384518938839772408095881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (353882027088425788201302715083041362714411335503883776512633810884675069329410708087802690303699357479097449606138952829228670107557437 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanH0) - ((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanP6) / (13 : Rat))) = N3.frac (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((200241328009566330791538629345218655956849095433367565500812399186935591123230663494371407090302599580221186860384518938839772408095881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (353882027088425788201302715083041362714411335503883776512633810884675069329410708087802690303699357479097449606138952829228670107557437 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3146999850600928120027690720525107734419050115734559404838123201664811461363566633465301514660698463091159133689146533963398420300996639097394290176516227712933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanH0) + ((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanP6) / (13 : Rat))) = N3.frac (3146999850600928120027690720525107734419050115734559404838123201664811461363566633465301514660698463091159133689146533963398420300996639097394290176516227712933) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11191342759 : Int) * 1099511627776 - (22382685517 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G028082F03AtanUp - q11EdgeS001G028082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3146999850600928120027690720525107734419050115734559404838123201664811461363566633465301514660698463091159133689146533963398420300996639097394290176516227712933 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanH0) + ((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G028082F03AtanUp - q11EdgeS001G028082F03AtanDown)) = N3.frac (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082F03AtanSeries.lo = N3.frac (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a0123f6653d5198
  have hBridge52 : q11EdgeS001G028082F03AtanSeries.hi = N3.frac (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40ded1f3a3bd21ee
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanH0) - ((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanP6) / (13 : Rat))) = q11EdgeS001G028082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanH0) + ((q11EdgeS001G028082F03AtanDown * q11EdgeS001G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G028082F03AtanUp - q11EdgeS001G028082F03AtanDown)) = q11EdgeS001G028082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9e3de5c4b2c196a : q11EdgeS001G028082F03AtanShifted.lo = N3.frac (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e31f3b7b69b2216 : q11EdgeS001G028082F03AtanShifted.hi = N3.frac (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanShifted_exact : atanS q11EdgeS001G028082F03AtanReduced = q11EdgeS001G028082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082F03AtanReduced q11EdgeS001G028082F03AtanRatio q11EdgeS001G028082F03AtanIndex q11EdgeS001G028082F03AtanSeries q11EdgeS001G028082F03AtanShifted
    q11EdgeS001G028082F03AtanIndex_exact q11EdgeS001G028082F03AtanRatio_exact q11EdgeS001G028082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F03AtanSeries.lo = N3.frac (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a0123f6653d5198
  have hBridge5 : q11EdgeS001G028082F03AtanSeries.hi = N3.frac (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40ded1f3a3bd21ee
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082F03AtanSeries.lo) = N3.frac (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082F03AtanSeries.hi) = N3.frac (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082F03AtanShifted.lo = N3.frac (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e3de5c4b2c196a
  have hBridge17 : q11EdgeS001G028082F03AtanShifted.hi = N3.frac (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e31f3b7b69b2216
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082F03AtanSeries.lo) = q11EdgeS001G028082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082F03AtanSeries.hi) = q11EdgeS001G028082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b29a8ca99e9cd191 : q11EdgeS001G028082F03AtanPositive.lo = N3.frac (4572250337064369068240293139052165770379968378659016289052256118442066190033986772487960396673861563553262372311500685218186243375200621100885860768782489166472157133685061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef48a344279356ea : q11EdgeS001G028082F03AtanPositive.hi = N3.frac (4572250337067051165946601471476553990679816315437934068472340285517850503621804754943826239918969987678727674130704769456850387653167485403202249764317105723930529111699687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F03AtanPositive_exact : atanP q11EdgeS001G028082F03AtanMagnitude = q11EdgeS001G028082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082F03AtanMagnitude q11EdgeS001G028082F03AtanReduced q11EdgeS001G028082F03AtanShifted q11EdgeS001G028082F03AtanPositive
    q11EdgeS001G028082F03AtanReduced_exact q11EdgeS001G028082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F03AtanMagnitude = N3.frac (9859439325876227345527) (200707954550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt7 : (1 : Int) * 200707954550000000000 < (9859439325876227345527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9658731371326227345526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082F03AtanShifted.lo = N3.frac (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e3de5c4b2c196a
  have hBridge24 : q11EdgeS001G028082F03AtanShifted.hi = N3.frac (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e31f3b7b69b2216
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3146999850741547283476674590587691781635083291977005008174466827155262186609891503440437857019017651503654129530040938075762181629322093161867830988138068690853 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4572250337064369068240293139052165770379968378659016289052256118442066190033986772487960396673861563553262372311500685218186243375200621100885860768782489166472157133685061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082F03AtanShifted.hi) = N3.frac (4572250337064369068240293139052165770379968378659016289052256118442066190033986772487960396673861563553262372311500685218186243375200621100885860768782489166472157133685061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3146999850600928120025238318077384943706815087919033928194512331109769546792334081155870716430245646884110661045341897416068274975226096154287735492670854674523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4572250337067051165946601471476553990679816315437934068472340285517850503621804754943826239918969987678727674130704769456850387653167485403202249764317105723930529111699687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082F03AtanShifted.lo) = N3.frac (4572250337067051165946601471476553990679816315437934068472340285517850503621804754943826239918969987678727674130704769456850387653167485403202249764317105723930529111699687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082F03AtanPositive.lo = N3.frac (4572250337064369068240293139052165770379968378659016289052256118442066190033986772487960396673861563553262372311500685218186243375200621100885860768782489166472157133685061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b29a8ca99e9cd191
  have hBridge46 : q11EdgeS001G028082F03AtanPositive.hi = N3.frac (4572250337067051165946601471476553990679816315437934068472340285517850503621804754943826239918969987678727674130704769456850387653167485403202249764317105723930529111699687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef48a344279356ea
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4572250337064369068240293139052165770379968378659016289052256118442066190033986772487960396673861563553262372311500685218186243375200621100885860768782489166472157133685061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4572250337064369068240293139052165770379968378659016289052256118442066190033986772487960396673861563553262372311500685218186243375200621100885860768782489166472157133685061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082F03AtanShifted.hi) = q11EdgeS001G028082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4572250337067051165946601471476553990679816315437934068472340285517850503621804754943826239918969987678727674130704769456850387653167485403202249764317105723930529111699687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4572250337067051165946601471476553990679816315437934068472340285517850503621804754943826239918969987678727674130704769456850387653167485403202249764317105723930529111699687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082F03AtanShifted.lo) = q11EdgeS001G028082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082F03AtanValue_exact : atanI q11EdgeS001G028082F03AtanArgument = q11EdgeS001G028082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082F03AtanArgument q11EdgeS001G028082F03AtanMagnitude q11EdgeS001G028082F03AtanPositive q11EdgeS001G028082F03AtanValue
    q11EdgeS001G028082F03AtanMagnitude_exact q11EdgeS001G028082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F03AtanArgument = N3.frac (9859439325876227345527) (200707954550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt7 : (0 : Int) * 200707954550000000000 ≤ (9859439325876227345527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9859439325876227345527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082F03AtanPositive.lo = N3.frac (4572250337064369068240293139052165770379968378659016289052256118442066190033986772487960396673861563553262372311500685218186243375200621100885860768782489166472157133685061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b29a8ca99e9cd191
  have hBridge10 : q11EdgeS001G028082F03AtanPositive.hi = N3.frac (4572250337067051165946601471476553990679816315437934068472340285517850503621804754943826239918969987678727674130704769456850387653167485403202249764317105723930529111699687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef48a344279356ea
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704729231722 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4572250337064369068240293139052165770379968378659016289052256118442066190033986772487960396673861563553262372311500685218186243375200621100885860768782489166472157133685061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2176349930206046403356613585919173178865841813004280888773471210164213183270456602423859519501723629441985586907157103911881227758706475443674990413515208640112748749737951232 rfl
  have hInt13 : (4572250337064369068240293139052165770379968378659016289052256118442066190033986772487960396673861563553262372311500685218186243375200621100885860768782489166472157133685061807 : Int) * 1099511627776 < ((1704729231722 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 772647668447587807338269011952810897366131006275916180072025983353593753910514704070478506674683425735248226823361764060322598663481675158068680091753629759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G028082F03AtanPositive.lo) = N3.frac (1704729231722) 1099511627776 := root129_rdn_cert (1704729231722 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704729231724 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4572250337067051165946601471476553990679816315437934068472340285517850503621804754943826239918969987678727674130704769456850387653167485403202249764317105723930529111699687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2176349946469762760352943530892680875696894883568139668348730601474990860142748681837539053125859830904968491177677186773140582166917756684611166355302377145878453218101428223 rfl
  have hInt17 : (4572250337067051165946601471476553990679816315437934068472340285517850503621804754943826239918969987678727674130704769456850387653167485403202249764317105723930529111699687249 : Int) * 1099511627776 ≤ (1704729231724 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 772647652183871450341939066979303200535077935712057400496766592042816077038222624656798973050547224272265322552841681199063244255270393917132504149966461254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G028082F03AtanPositive.hi) = N3.frac (1704729231724) 1099511627776 := root129_rup_cert (1704729231724 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082F03AtanValue.lo = N3.frac (852364615861) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G028082F03AtanValue.hi = N3.frac (426182307931) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704729231722 : Int) * 549755813888 = (852364615861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082F03AtanPositive.lo) = q11EdgeS001G028082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704729231724 : Int) * 274877906944 = (426182307931 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082F03AtanPositive.hi) = q11EdgeS001G028082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082F03 : EV := ⟨⟨((5232007413657 : Rat) / 1099511627776), ((5232007413665 : Rat) / 1099511627776)⟩, ⟨((3903374555045 : Rat) / 2199023255552), ((3903374555047 : Rat) / 2199023255552)⟩, ⟨((852364615861 : Rat) / 549755813888), ((426182307931 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G028082F03AtU_exact : edge q11EdgeS001G028082F03U q11EdgeS001G028082Y = q11EdgeS001G028082F03 := by
  refine q11Edge082_exact q11EdgeS001G028082F03U q11EdgeS001G028082Y q11EdgeS001G028082F03LogArgument q11EdgeS001G028082F03AtanArgument q11EdgeS001G028082F03LogValue q11EdgeS001G028082F03AtanValue q11EdgeS001G028082F03
    q11EdgeS001G028082F03LogArgument_exact q11EdgeS001G028082F03AtanArgument_exact q11EdgeS001G028082F03LogValue_exact q11EdgeS001G028082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F03U = N3.frac (29578317977628682036581) (5013827087476470845000) := rfl
  have hBridge5 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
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
  have hInt17 : 0 < (5013827087476470845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013827087476470844999 rfl
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (29578317977628682036581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29578317977628682036581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082F03LogValue.lo = N3.frac (3903374555045) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G028082F03LogValue.hi = N3.frac (3903374555047) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3903374555045 : Int) * (2199023255552 : Int) = (3903374555045 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.lo) = N3.frac (3903374555045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3903374555047 : Int) * (2199023255552 : Int) = (3903374555047 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.hi) = N3.frac (3903374555047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082F03AtanValue.lo = N3.frac (852364615861) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G028082F03AtanValue.hi = N3.frac (426182307931) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3903374555045 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704351299493 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.lo) - (1 : Rat)) = N3.frac (1704351299493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29578317977628682036581 : Int) * (1704351299493 : Int) * (11025522364677311205771512381440000 : Int) = (50411844681988607931675733112753433 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.lo) - (1 : Rat))) = N3.frac (50411844681988607931675733112753433) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (852364615861 : Int) * (4306844673702074689754497024 : Int) = (801920430844958423988515625 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082F03AtanValue.lo) = N3.frac (801920430844958423988515625) (4306844673702074689754497024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50411844681988607931675733112753433 : Int) * 4306844673702074689754497024 + (801920430844958423988515625 : Int) * 11025522364677311205771512381440000) * (11025522364677311205771512381440000 : Int) = (52464760984951701497086333112753433 : Int) * 11025522364677311205771512381440000 * 4306844673702074689754497024 := rfl
  have hBridge57 : ((q11EdgeS001G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F03AtanValue.lo)) = N3.frac (52464760984951701497086333112753433) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3903374555047 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704351299495 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.hi) - (1 : Rat)) = N3.frac (1704351299495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2205104472935462241154302476288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29578317977628682036581 : Int) * (1704351299495 : Int) * (2205104472935462241154302476288000 : Int) = (10082368936409552913526198095365319 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.hi) - (1 : Rat))) = N3.frac (10082368936409552913526198095365319) (2205104472935462241154302476288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (426182307931 : Int) * (2153422336851037344877248512 : Int) = (400960215422949621262734375 : Int) * 1002765417495294169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082F03AtanValue.hi) = N3.frac (400960215422949621262734375) (2153422336851037344877248512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2205104472935462241154302476288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2205104472935462241154302476288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10082368936409552913526198095365319 : Int) * 2153422336851037344877248512 + (400960215422949621262734375 : Int) * 2205104472935462241154302476288000) * (2205104472935462241154302476288000 : Int) = (10492952197002653325699238095365319 : Int) * 2205104472935462241154302476288000 * 2153422336851037344877248512 := rfl
  have hBridge77 : ((q11EdgeS001G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F03AtanValue.hi)) = N3.frac (10492952197002653325699238095365319) (2205104472935462241154302476288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11025522364677311205771512381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5232007413657 : Int) * 11025522364677311205771512381440000 ≤ (52464760984951701497086333112753433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10272578704735615899248813836075008 rfl
  have hInt80 : (52464760984951701497086333112753433 : Int) * 1099511627776 < ((5232007413657 : Int)+1) * 11025522364677311205771512381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752943659941695306522698545364991 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F03AtanValue.lo))) = N3.frac (5232007413657) 1099511627776 := root129_rdn_cert (5232007413657 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2205104472935462241154302476288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5232007413665 : Int)-1) * 2205104472935462241154302476288000 < (10492952197002653325699238095365319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157100000538010728582247868268543 rfl
  have hInt84 : (10492952197002653325699238095365319 : Int) * 1099511627776 ≤ (5232007413665 : Int) * 2205104472935462241154302476288000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2048004472397451512572054608019456 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F03AtanValue.hi))) = N3.frac (5232007413665) 1099511627776 := root129_rup_cert (5232007413665 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082F03.g.lo = N3.frac (5232007413657) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5232007413657 : Int) * 1099511627776 = (5232007413657 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F03AtanValue.lo))) = q11EdgeS001G028082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082F03.g.hi = N3.frac (5232007413665) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5232007413665 : Int) * 1099511627776 = (5232007413665 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F03AtanValue.hi))) = q11EdgeS001G028082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082F03.l.lo = N3.frac (3903374555045) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3903374555045 : Int) * 2199023255552 = (3903374555045 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.lo) = q11EdgeS001G028082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082F03.l.hi = N3.frac (3903374555047) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3903374555047 : Int) * 2199023255552 = (3903374555047 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F03LogValue.hi) = q11EdgeS001G028082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082F03.a.lo = N3.frac (852364615861) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (852364615861 : Int) * 549755813888 = (852364615861 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G028082F03AtanValue.lo = q11EdgeS001G028082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082F03.a.hi = N3.frac (426182307931) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (426182307931 : Int) * 274877906944 = (426182307931 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G028082F03AtanValue.hi = q11EdgeS001G028082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082F03_exact : edge (q11EdgeS001G028082X + frequencyEdge 3) q11EdgeS001G028082Y = q11EdgeS001G028082F03 := by
  rw [q11EdgeS001G028082F03U_exact]
  exact q11EdgeS001G028082F03AtU_exact

end Li2Lean.P0.Q11Data
end
