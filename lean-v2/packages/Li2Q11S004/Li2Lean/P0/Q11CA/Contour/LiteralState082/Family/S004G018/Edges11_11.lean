/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G018.Coordinates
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
def q11EdgeS004G018082F02U : Rat := ((6546505323773413868429 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082F02LogArgument : Rat := ((44010268036200714596803734307012310522928041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082F02AtanArgument : Rat := ((6546505323773413868429 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082F02U_exact : q11EdgeS004G018082X + frequencyEdge 2 = q11EdgeS004G018082F02U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 2 + (5 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (6546505323773413868429 : Int) * 1425974688813266605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G018082X + frequencyEdge 2) = N3.frac (6546505323773413868429) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082F02U = N3.frac (6546505323773413868429) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6546505323773413868429 : Int) * 1425974688813266605000 = (6546505323773413868429 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X + frequencyEdge 2) = q11EdgeS004G018082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082F02LogArgument_exact : q11EdgeS004G018082F02U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082F02LogArgument := by
  have hBridge1 : q11EdgeS004G018082F02U = N3.frac (6546505323773413868429) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6546505323773413868429 : Int) * (6546505323773413868429 : Int) * (2033403813136092531312791050808226025000000 : Int) = (42856731954193650342703109307012310522928041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082F02U * q11EdgeS004G018082F02U) = N3.frac (42856731954193650342703109307012310522928041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02U ^ 2) = (q11EdgeS004G018082F02U * q11EdgeS004G018082F02U) := pow_two q11EdgeS004G018082F02U
  have hBridge8 : (q11EdgeS004G018082F02U ^ 2) = N3.frac (42856731954193650342703109307012310522928041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt10 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214805594155000000 : Int) * (214805594155000000 : Int) * (81336152525443701252511642032329041 : Int) = (46141443280282570164025000000000000 : Int) * 285194937762653321 * 285194937762653321 := rfl
  have hBridge14 : (q11EdgeS004G018082Y * q11EdgeS004G018082Y) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G018082Y ^ 2) = (q11EdgeS004G018082Y * q11EdgeS004G018082Y) := pow_two q11EdgeS004G018082Y
  have hBridge16 : (q11EdgeS004G018082Y ^ 2) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := hBridge15.trans hBridge14
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((42856731954193650342703109307012310522928041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (44010268036200714596803734307012310522928041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082F02U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (44010268036200714596803734307012310522928041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082F02LogArgument = N3.frac (44010268036200714596803734307012310522928041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44010268036200714596803734307012310522928041 : Int) * 2033403813136092531312791050808226025000000 = (44010268036200714596803734307012310522928041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082F02U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082F02AtanArgument_exact : q11EdgeS004G018082F02U / q11EdgeS004G018082Y = q11EdgeS004G018082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G018082F02U = N3.frac (6546505323773413868429) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6546505323773413868429 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (6546505323773413868429 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082F02U / q11EdgeS004G018082Y) = N3.frac (6546505323773413868429) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082F02AtanArgument = N3.frac (6546505323773413868429) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6546505323773413868429 : Int) * 1074027970775000000000 = (6546505323773413868429 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082F02U / q11EdgeS004G018082Y) = q11EdgeS004G018082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082F02LogK : Int := 5
def q11EdgeS004G018082F02LogDown : Rat := ((371834970865 : Rat) / 549755813888)
def q11EdgeS004G018082F02LogUp : Rat := ((743669941731 : Rat) / 1099511627776)
def q11EdgeS004G018082F02LogY : Rat := ((-177920843023 : Rat) / 921590784753)
theorem q11EdgeS004G018082F02LogK_exact : logRed q11EdgeS004G018082F02LogArgument = q11EdgeS004G018082F02LogK := by
  have hBridge1 : q11EdgeS004G018082F02LogArgument = N3.frac (44010268036200714596803734307012310522928041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-995569818972040516387297862043401039990439 : Int) * 44010268036200714596803734307012310522928041 + (21547758639311077899272564413831800821667637 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082F02LogArgument.num = (44010268036200714596803734307012310522928041 : Int) ∧ q11EdgeS004G018082F02LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (-995569818972040516387297862043401039990439) (21547758639311077899272564413831800821667637) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 44010268036200714596803734307012310522928041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (44010268036200714596803734307012310522928041 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 44010268036200714596803734307012310522928041 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2033403813136092531312791050808226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2033403813136092531312791050808226025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2033403813136092531312791050808226025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32534461010177480501004656812931616400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44010268036200714596803734307012310522928041 : Int) * 1 * (32534461010177480501004656812931616400000000 : Int) = (44010268036200714596803734307012310522928041 : Int) * 2033403813136092531312791050808226025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082F02LogArgument / pow2z (4 : Int)) = N3.frac (44010268036200714596803734307012310522928041) (32534461010177480501004656812931616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (32534461010177480501004656812931616400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32534461010177480501004656812931616399999999 rfl
  have hInt41 : (4 : Int) * 32534461010177480501004656812931616400000000 < (44010268036200714596803734307012310522928041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892960067892221786392575669310465968784122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G018082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G018082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 44010268036200714596803734307012310522928041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G018082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G018082F02LogDown_exact : rdn (q11EdgeS004G018082F02LogArgument / pow2z q11EdgeS004G018082F02LogK) = q11EdgeS004G018082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G018082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F02LogArgument = N3.frac (44010268036200714596803734307012310522928041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (65068922020354961002009313625863232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44010268036200714596803734307012310522928041 : Int) * 1 * (65068922020354961002009313625863232800000000 : Int) = (44010268036200714596803734307012310522928041 : Int) * 2033403813136092531312791050808226025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F02LogArgument / pow2z q11EdgeS004G018082F02LogK) = N3.frac (44010268036200714596803734307012310522928041) (65068922020354961002009313625863232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (65068922020354961002009313625863232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (743669941730 : Int) * 65068922020354961002009313625863232800000000 ≤ (44010268036200714596803734307012310522928041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29822878705388757635515517009959385624866816 rfl
  have hInt18 : (44010268036200714596803734307012310522928041 : Int) * 1099511627776 < ((743669941730 : Int)+1) * 65068922020354961002009313625863232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35246043314966203366493796615903847175133183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082F02LogArgument / pow2z q11EdgeS004G018082F02LogK)) = N3.frac (743669941730) 1099511627776 := root129_rdn_cert (743669941730 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082F02LogDown = N3.frac (371834970865) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (743669941730 : Int) * 549755813888 = (371834970865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082F02LogArgument / pow2z q11EdgeS004G018082F02LogK)) = q11EdgeS004G018082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082F02LogUp_exact : rup (q11EdgeS004G018082F02LogArgument / pow2z q11EdgeS004G018082F02LogK) = q11EdgeS004G018082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G018082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F02LogArgument = N3.frac (44010268036200714596803734307012310522928041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (65068922020354961002009313625863232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44010268036200714596803734307012310522928041 : Int) * 1 * (65068922020354961002009313625863232800000000 : Int) = (44010268036200714596803734307012310522928041 : Int) * 2033403813136092531312791050808226025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F02LogArgument / pow2z q11EdgeS004G018082F02LogK) = N3.frac (44010268036200714596803734307012310522928041) (65068922020354961002009313625863232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (65068922020354961002009313625863232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((743669941731 : Int)-1) * 65068922020354961002009313625863232800000000 < (44010268036200714596803734307012310522928041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29822878705388757635515517009959385624866815 rfl
  have hInt18 : (44010268036200714596803734307012310522928041 : Int) * 1099511627776 ≤ (743669941731 : Int) * 65068922020354961002009313625863232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35246043314966203366493796615903847175133184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082F02LogArgument / pow2z q11EdgeS004G018082F02LogK)) = N3.frac (743669941731) 1099511627776 := root129_rup_cert (743669941731 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082F02LogUp = N3.frac (743669941731) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (743669941731 : Int) * 1099511627776 = (743669941731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082F02LogArgument / pow2z q11EdgeS004G018082F02LogK)) = q11EdgeS004G018082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082F02LogY_exact : logCoordinate q11EdgeS004G018082F02LogDown = q11EdgeS004G018082F02LogY := by
  have hBridge1 : q11EdgeS004G018082F02LogDown = N3.frac (371834970865) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((371834970865 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-177920843023 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082F02LogDown - (1 : Rat)) = N3.frac (-177920843023) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((371834970865 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (921590784753 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082F02LogDown + (1 : Rat)) = N3.frac (921590784753) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-177920843023 : Int) * 549755813888 * (921590784753 : Int) = (-177920843023 : Int) * 549755813888 * (921590784753 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082F02LogDown - (1 : Rat)) / (q11EdgeS004G018082F02LogDown + (1 : Rat))) = N3.frac (-177920843023) (921590784753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082F02LogDown = ((q11EdgeS004G018082F02LogDown - (1 : Rat)) / (q11EdgeS004G018082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082F02LogDown = N3.frac (-177920843023) (921590784753) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt23 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-177920843023 : Int) * 921590784753 = (-177920843023 : Int) * 921590784753 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082F02LogDown = q11EdgeS004G018082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082F02LogH0 : Rat := ((745958698418012088237302337101591024516937210688389591811436039517216529287271658014560416784562645969744908059130747028 : Rat) / 736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415)
def q11EdgeS004G018082F02LogH1 : Rat := ((295731752872128169261776008420883278996917283567713492339909868369049696291013180215628203284797 : Rat) / 867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935)
def q11EdgeS004G018082F02LogH2 : Rat := ((209823720470529257939877042242434472438736264584027762749584652241891488 : Rat) / 1021121664444906054130142674983127126093288660097381439285660922639756215)
def q11EdgeS004G018082F02LogH3 : Rat := ((247636644185697489130116698675366456646631638167 : Rat) / 1683175027779235304212350303222369560599874382189)
def q11EdgeS004G018082F02LogH4 : Rat := ((32415918375071680875380 : Rat) / 283109858180550125757003)
def q11EdgeS004G018082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082F02LogP1 : Rat := ((31655826382015007778529 : Rat) / 849329574541650377271009)
def q11EdgeS004G018082F02LogP2 : Rat := ((1002091343928277377186987287937572375513403841 : Rat) / 721360726191100844662435844238158383114231878081)
def q11EdgeS004G018082F02LogP3 : Rat := ((31722029602313637677525100692330137276049725543937546849516665929889 : Rat) / 612672998666943632478085604989876275655973196058428863571396553583853729)
def q11EdgeS004G018082F02LogP4 : Rat := ((1004187061575981097025350195983731471268885433886828617336245306053785876344568253953553281 : Rat) / 520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561)
def q11EdgeS004G018082F02LogP5 : Rat := ((31788371276315071525770202066820724067437249120977996906185744319740260914845044497296735215769918498293849303649 : Rat) / 441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049)
def q11EdgeS004G018082F02LogP6 : Rat := ((1006287162090062725785605917113017957107088841339313102399761701734590477696602896638104587682006427981593286739827117422630065063552321 : Rat) / 375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441)
theorem q11EdgeS004G018082F02LogH6_exact : hsum (q11EdgeS004G018082F02LogY ^ 2) 6 0 = q11EdgeS004G018082F02LogH6 := by
  have hBridge1 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt2 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge6 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge8 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082F02LogH5_exact : hsum (q11EdgeS004G018082F02LogY ^ 2) 5 1 = q11EdgeS004G018082F02LogH5 := by
  have hBridge1 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt2 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge6 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge8 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31655826382015007778529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 849329574541650377271009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH6)) = q11EdgeS004G018082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 5 0 q11EdgeS004G018082F02LogH6 q11EdgeS004G018082F02LogH5 q11EdgeS004G018082F02LogH6_exact hBridge32
theorem q11EdgeS004G018082F02LogH4_exact : hsum (q11EdgeS004G018082F02LogY ^ 2) 4 2 = q11EdgeS004G018082F02LogH4 := by
  have hBridge1 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt2 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge6 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge8 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F02LogH4 = N3.frac (32415918375071680875380) (283109858180550125757003) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31655826382015007778529 : Int) * (1 : Int) * (849329574541650377271009 : Int) = (2877802398365000707139 : Int) * 849329574541650377271009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH5) = N3.frac (2877802398365000707139) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (283109858180550125757003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 849329574541650377271009 + (2877802398365000707139 : Int) * 9) * (283109858180550125757003 : Int) = (32415918375071680875380 : Int) * 9 * 849329574541650377271009 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH5)) = N3.frac (32415918375071680875380) (283109858180550125757003) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (283109858180550125757003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (283109858180550125757003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32415918375071680875380 : Int) * 283109858180550125757003 = (32415918375071680875380 : Int) * 283109858180550125757003 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH5)) = q11EdgeS004G018082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 4 1 q11EdgeS004G018082F02LogH5 q11EdgeS004G018082F02LogH4 q11EdgeS004G018082F02LogH5_exact hBridge32
theorem q11EdgeS004G018082F02LogH3_exact : hsum (q11EdgeS004G018082F02LogY ^ 2) 3 3 = q11EdgeS004G018082F02LogH3 := by
  have hBridge1 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt2 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge6 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge8 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F02LogH3 = N3.frac (247636644185697489130116698675366456646631638167) (1683175027779235304212350303222369560599874382189) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F02LogH4 = N3.frac (32415918375071680875380) (283109858180550125757003) := rfl
  have hInt19 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (283109858180550125757003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (240453575397033614887478614746052794371410626027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31655826382015007778529 : Int) * (32415918375071680875380 : Int) * (240453575397033614887478614746052794371410626027 : Int) = (1026152684094839177519726275616237467888716020 : Int) * 849329574541650377271009 * 283109858180550125757003 := rfl
  have hBridge23 : ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH4) = N3.frac (1026152684094839177519726275616237467888716020) (240453575397033614887478614746052794371410626027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240453575397033614887478614746052794371410626027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1683175027779235304212350303222369560599874382189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 240453575397033614887478614746052794371410626027 + (1026152684094839177519726275616237467888716020 : Int) * 7) * (1683175027779235304212350303222369560599874382189 : Int) = (247636644185697489130116698675366456646631638167 : Int) * 7 * 240453575397033614887478614746052794371410626027 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH4)) = N3.frac (247636644185697489130116698675366456646631638167) (1683175027779235304212350303222369560599874382189) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1683175027779235304212350303222369560599874382189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1683175027779235304212350303222369560599874382189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247636644185697489130116698675366456646631638167 : Int) * 1683175027779235304212350303222369560599874382189 = (247636644185697489130116698675366456646631638167 : Int) * 1683175027779235304212350303222369560599874382189 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH4)) = q11EdgeS004G018082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 3 2 q11EdgeS004G018082F02LogH4 q11EdgeS004G018082F02LogH3 q11EdgeS004G018082F02LogH4_exact hBridge32
theorem q11EdgeS004G018082F02LogH2_exact : hsum (q11EdgeS004G018082F02LogY ^ 2) 2 4 = q11EdgeS004G018082F02LogH2 := by
  have hBridge1 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt2 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge6 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge8 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F02LogH2 = N3.frac (209823720470529257939877042242434472438736264584027762749584652241891488) (1021121664444906054130142674983127126093288660097381439285660922639756215) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F02LogH3 = N3.frac (247636644185697489130116698675366456646631638167) (1683175027779235304212350303222369560599874382189) := rfl
  have hInt19 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1683175027779235304212350303222369560599874382189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204224332888981210826028534996625425218657732019476287857132184527951243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31655826382015007778529 : Int) * (247636644185697489130116698675366456646631638167 : Int) * (204224332888981210826028534996625425218657732019476287857132184527951243 : Int) = (1119877516309609422769701449161809444015706512910294978490493542788049 : Int) * 849329574541650377271009 * 1683175027779235304212350303222369560599874382189 := rfl
  have hBridge23 : ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH3) = N3.frac (1119877516309609422769701449161809444015706512910294978490493542788049) (204224332888981210826028534996625425218657732019476287857132184527951243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204224332888981210826028534996625425218657732019476287857132184527951243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1021121664444906054130142674983127126093288660097381439285660922639756215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204224332888981210826028534996625425218657732019476287857132184527951243 + (1119877516309609422769701449161809444015706512910294978490493542788049 : Int) * 5) * (1021121664444906054130142674983127126093288660097381439285660922639756215 : Int) = (209823720470529257939877042242434472438736264584027762749584652241891488 : Int) * 5 * 204224332888981210826028534996625425218657732019476287857132184527951243 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH3)) = N3.frac (209823720470529257939877042242434472438736264584027762749584652241891488) (1021121664444906054130142674983127126093288660097381439285660922639756215) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1021121664444906054130142674983127126093288660097381439285660922639756215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1021121664444906054130142674983127126093288660097381439285660922639756215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209823720470529257939877042242434472438736264584027762749584652241891488 : Int) * 1021121664444906054130142674983127126093288660097381439285660922639756215 = (209823720470529257939877042242434472438736264584027762749584652241891488 : Int) * 1021121664444906054130142674983127126093288660097381439285660922639756215 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH3)) = q11EdgeS004G018082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 2 3 q11EdgeS004G018082F02LogH3 q11EdgeS004G018082F02LogH2 q11EdgeS004G018082F02LogH3_exact hBridge32
theorem q11EdgeS004G018082F02LogH1_exact : hsum (q11EdgeS004G018082F02LogY ^ 2) 1 5 = q11EdgeS004G018082F02LogH1 := by
  have hBridge1 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt2 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge6 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge8 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F02LogH1 = N3.frac (295731752872128169261776008420883278996917283567713492339909868369049696291013180215628203284797) (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F02LogH2 = N3.frac (209823720470529257939877042242434472438736264584027762749584652241891488) (1021121664444906054130142674983127126093288660097381439285660922639756215) := rfl
  have hInt19 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1021121664444906054130142674983127126093288660097381439285660922639756215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31655826382015007778529 : Int) * (209823720470529257939877042242434472438736264584027762749584652241891488 : Int) * (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 : Int) = (6642143266043522524922995150428762001979865357247353816248256528955297133959220206787954261152 : Int) * 849329574541650377271009 * 1021121664444906054130142674983127126093288660097381439285660922639756215 := rfl
  have hBridge23 : ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH2) = N3.frac (6642143266043522524922995150428762001979865357247353816248256528955297133959220206787954261152) (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 + (6642143266043522524922995150428762001979865357247353816248256528955297133959220206787954261152 : Int) * 3) * (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 : Int) = (295731752872128169261776008420883278996917283567713492339909868369049696291013180215628203284797 : Int) * 3 * 867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH2)) = N3.frac (295731752872128169261776008420883278996917283567713492339909868369049696291013180215628203284797) (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (295731752872128169261776008420883278996917283567713492339909868369049696291013180215628203284797 : Int) * 867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 = (295731752872128169261776008420883278996917283567713492339909868369049696291013180215628203284797 : Int) * 867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH2)) = q11EdgeS004G018082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 1 4 q11EdgeS004G018082F02LogH2 q11EdgeS004G018082F02LogH1 q11EdgeS004G018082F02LogH2_exact hBridge32
theorem q11EdgeS004G018082F02LogH0_exact : hsum (q11EdgeS004G018082F02LogY ^ 2) 0 6 = q11EdgeS004G018082F02LogH0 := by
  have hBridge1 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt2 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge6 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge8 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F02LogH0 = N3.frac (745958698418012088237302337101591024516937210688389591811436039517216529287271658014560416784562645969744908059130747028) (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F02LogH1 = N3.frac (295731752872128169261776008420883278996917283567713492339909868369049696291013180215628203284797) (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935) := rfl
  have hInt19 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31655826382015007778529 : Int) * (295731752872128169261776008420883278996917283567713492339909868369049696291013180215628203284797 : Int) * (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 : Int) = (9361633024569057449653388290765634022772866897104344906096590257687073193410446820059733964787832044653958423688723613 : Int) * 849329574541650377271009 * 867268828818253940210559039811363550984812254631398415570984835520283197471161880026520747070935 := rfl
  have hBridge23 : ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH1) = N3.frac (9361633024569057449653388290765634022772866897104344906096590257687073193410446820059733964787832044653958423688723613) (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 + (9361633024569057449653388290765634022772866897104344906096590257687073193410446820059733964787832044653958423688723613 : Int) * 1) * (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 : Int) = (745958698418012088237302337101591024516937210688389591811436039517216529287271658014560416784562645969744908059130747028 : Int) * 1 * 736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH1)) = N3.frac (745958698418012088237302337101591024516937210688389591811436039517216529287271658014560416784562645969744908059130747028) (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (745958698418012088237302337101591024516937210688389591811436039517216529287271658014560416784562645969744908059130747028 : Int) * 736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 = (745958698418012088237302337101591024516937210688389591811436039517216529287271658014560416784562645969744908059130747028 : Int) * 736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082F02LogY ^ 2) * q11EdgeS004G018082F02LogH1)) = q11EdgeS004G018082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 0 5 q11EdgeS004G018082F02LogH1 q11EdgeS004G018082F02LogH0 q11EdgeS004G018082F02LogH1_exact hBridge32
theorem q11EdgeS004G018082F02LogP0_exact : (q11EdgeS004G018082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082F02LogP0 := by
  have hBridge1 : q11EdgeS004G018082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082F02LogP1_exact : (q11EdgeS004G018082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082F02LogP1 := by
  have hBridge1 : q11EdgeS004G018082F02LogP1 = N3.frac (31655826382015007778529) (849329574541650377271009) := rfl
  have hBridge2 : q11EdgeS004G018082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt4 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge8 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge10 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31655826382015007778529 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 1 * 849329574541650377271009 := rfl
  have hBridge15 : (q11EdgeS004G018082F02LogP0 * (q11EdgeS004G018082F02LogY ^ 2)) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31655826382015007778529 : Int) * 849329574541650377271009 = (31655826382015007778529 : Int) * 849329574541650377271009 := rfl
  have hBridge19 : (q11EdgeS004G018082F02LogP0 * (q11EdgeS004G018082F02LogY ^ 2)) = q11EdgeS004G018082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 0 q11EdgeS004G018082F02LogP0 q11EdgeS004G018082F02LogP1 q11EdgeS004G018082F02LogP0_exact hBridge19
theorem q11EdgeS004G018082F02LogP2_exact : (q11EdgeS004G018082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082F02LogP2 := by
  have hBridge1 : q11EdgeS004G018082F02LogP2 = N3.frac (1002091343928277377186987287937572375513403841) (721360726191100844662435844238158383114231878081) := rfl
  have hBridge2 : q11EdgeS004G018082F02LogP1 = N3.frac (31655826382015007778529) (849329574541650377271009) := rfl
  have hBridge3 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt4 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge8 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge10 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge9.trans hBridge8
  have hInt11 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (721360726191100844662435844238158383114231878081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31655826382015007778529 : Int) * (31655826382015007778529 : Int) * (721360726191100844662435844238158383114231878081 : Int) = (1002091343928277377186987287937572375513403841 : Int) * 849329574541650377271009 * 849329574541650377271009 := rfl
  have hBridge15 : (q11EdgeS004G018082F02LogP1 * (q11EdgeS004G018082F02LogY ^ 2)) = N3.frac (1002091343928277377186987287937572375513403841) (721360726191100844662435844238158383114231878081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (721360726191100844662435844238158383114231878081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (721360726191100844662435844238158383114231878081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002091343928277377186987287937572375513403841 : Int) * 721360726191100844662435844238158383114231878081 = (1002091343928277377186987287937572375513403841 : Int) * 721360726191100844662435844238158383114231878081 := rfl
  have hBridge19 : (q11EdgeS004G018082F02LogP1 * (q11EdgeS004G018082F02LogY ^ 2)) = q11EdgeS004G018082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 1 q11EdgeS004G018082F02LogP1 q11EdgeS004G018082F02LogP2 q11EdgeS004G018082F02LogP1_exact hBridge19
theorem q11EdgeS004G018082F02LogP3_exact : (q11EdgeS004G018082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082F02LogP3 := by
  have hBridge1 : q11EdgeS004G018082F02LogP3 = N3.frac (31722029602313637677525100692330137276049725543937546849516665929889) (612672998666943632478085604989876275655973196058428863571396553583853729) := rfl
  have hBridge2 : q11EdgeS004G018082F02LogP2 = N3.frac (1002091343928277377186987287937572375513403841) (721360726191100844662435844238158383114231878081) := rfl
  have hBridge3 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt4 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge8 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge10 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge9.trans hBridge8
  have hInt11 : (721360726191100844662435844238158383114231878081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (612672998666943632478085604989876275655973196058428863571396553583853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1002091343928277377186987287937572375513403841 : Int) * (31655826382015007778529 : Int) * (612672998666943632478085604989876275655973196058428863571396553583853729 : Int) = (31722029602313637677525100692330137276049725543937546849516665929889 : Int) * 721360726191100844662435844238158383114231878081 * 849329574541650377271009 := rfl
  have hBridge15 : (q11EdgeS004G018082F02LogP2 * (q11EdgeS004G018082F02LogY ^ 2)) = N3.frac (31722029602313637677525100692330137276049725543937546849516665929889) (612672998666943632478085604989876275655973196058428863571396553583853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (612672998666943632478085604989876275655973196058428863571396553583853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (612672998666943632478085604989876275655973196058428863571396553583853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31722029602313637677525100692330137276049725543937546849516665929889 : Int) * 612672998666943632478085604989876275655973196058428863571396553583853729 = (31722029602313637677525100692330137276049725543937546849516665929889 : Int) * 612672998666943632478085604989876275655973196058428863571396553583853729 := rfl
  have hBridge19 : (q11EdgeS004G018082F02LogP2 * (q11EdgeS004G018082F02LogY ^ 2)) = q11EdgeS004G018082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 2 q11EdgeS004G018082F02LogP2 q11EdgeS004G018082F02LogP3 q11EdgeS004G018082F02LogP2_exact hBridge19
theorem q11EdgeS004G018082F02LogP4_exact : (q11EdgeS004G018082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082F02LogP4 := by
  have hBridge1 : q11EdgeS004G018082F02LogP4 = N3.frac (1004187061575981097025350195983731471268885433886828617336245306053785876344568253953553281) (520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561) := rfl
  have hBridge2 : q11EdgeS004G018082F02LogP3 = N3.frac (31722029602313637677525100692330137276049725543937546849516665929889) (612672998666943632478085604989876275655973196058428863571396553583853729) := rfl
  have hBridge3 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt4 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge8 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge10 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge9.trans hBridge8
  have hInt11 : (612672998666943632478085604989876275655973196058428863571396553583853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31722029602313637677525100692330137276049725543937546849516665929889 : Int) * (31655826382015007778529 : Int) * (520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561 : Int) = (1004187061575981097025350195983731471268885433886828617336245306053785876344568253953553281 : Int) * 612672998666943632478085604989876275655973196058428863571396553583853729 * 849329574541650377271009 := rfl
  have hBridge15 : (q11EdgeS004G018082F02LogP3 * (q11EdgeS004G018082F02LogY ^ 2)) = N3.frac (1004187061575981097025350195983731471268885433886828617336245306053785876344568253953553281) (520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004187061575981097025350195983731471268885433886828617336245306053785876344568253953553281 : Int) * 520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561 = (1004187061575981097025350195983731471268885433886828617336245306053785876344568253953553281 : Int) * 520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561 := rfl
  have hBridge19 : (q11EdgeS004G018082F02LogP3 * (q11EdgeS004G018082F02LogY ^ 2)) = q11EdgeS004G018082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 3 q11EdgeS004G018082F02LogP3 q11EdgeS004G018082F02LogP4 q11EdgeS004G018082F02LogP3_exact hBridge19
theorem q11EdgeS004G018082F02LogP5_exact : (q11EdgeS004G018082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082F02LogP5 := by
  have hBridge1 : q11EdgeS004G018082F02LogP5 = N3.frac (31788371276315071525770202066820724067437249120977996906185744319740260914845044497296735215769918498293849303649) (441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049) := rfl
  have hBridge2 : q11EdgeS004G018082F02LogP4 = N3.frac (1004187061575981097025350195983731471268885433886828617336245306053785876344568253953553281) (520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561) := rfl
  have hBridge3 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt4 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge8 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge10 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge9.trans hBridge8
  have hInt11 : (520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1004187061575981097025350195983731471268885433886828617336245306053785876344568253953553281 : Int) * (31655826382015007778529 : Int) * (441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049 : Int) = (31788371276315071525770202066820724067437249120977996906185744319740260914845044497296735215769918498293849303649 : Int) * 520361297290952364126335423886818130590887352778839049342590901312169918482697128015912448242561 * 849329574541650377271009 := rfl
  have hBridge15 : (q11EdgeS004G018082F02LogP4 * (q11EdgeS004G018082F02LogY ^ 2)) = N3.frac (31788371276315071525770202066820724067437249120977996906185744319740260914845044497296735215769918498293849303649) (441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31788371276315071525770202066820724067437249120977996906185744319740260914845044497296735215769918498293849303649 : Int) * 441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049 = (31788371276315071525770202066820724067437249120977996906185744319740260914845044497296735215769918498293849303649 : Int) * 441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049 := rfl
  have hBridge19 : (q11EdgeS004G018082F02LogP4 * (q11EdgeS004G018082F02LogY ^ 2)) = q11EdgeS004G018082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 4 q11EdgeS004G018082F02LogP4 q11EdgeS004G018082F02LogP5 q11EdgeS004G018082F02LogP4_exact hBridge19
theorem q11EdgeS004G018082F02LogP6_exact : (q11EdgeS004G018082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082F02LogP6 := by
  have hBridge1 : q11EdgeS004G018082F02LogP6 = N3.frac (1006287162090062725785605917113017957107088841339313102399761701734590477696602896638104587682006427981593286739827117422630065063552321) (375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441) := rfl
  have hBridge2 : q11EdgeS004G018082F02LogP5 = N3.frac (31788371276315071525770202066820724067437249120977996906185744319740260914845044497296735215769918498293849303649) (441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049) := rfl
  have hBridge3 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hInt4 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge8 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge10 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge9.trans hBridge8
  have hInt11 : (441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31788371276315071525770202066820724067437249120977996906185744319740260914845044497296735215769918498293849303649 : Int) * (31655826382015007778529 : Int) * (375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441 : Int) = (1006287162090062725785605917113017957107088841339313102399761701734590477696602896638104587682006427981593286739827117422630065063552321 : Int) * 441958239236065818472589369286495234296498606274771148143203669555717673656316726716700409691864888355054569781265214049 * 849329574541650377271009 := rfl
  have hBridge15 : (q11EdgeS004G018082F02LogP5 * (q11EdgeS004G018082F02LogY ^ 2)) = N3.frac (1006287162090062725785605917113017957107088841339313102399761701734590477696602896638104587682006427981593286739827117422630065063552321) (375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006287162090062725785605917113017957107088841339313102399761701734590477696602896638104587682006427981593286739827117422630065063552321 : Int) * 375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441 = (1006287162090062725785605917113017957107088841339313102399761701734590477696602896638104587682006427981593286739827117422630065063552321 : Int) * 375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441 := rfl
  have hBridge19 : (q11EdgeS004G018082F02LogP5 * (q11EdgeS004G018082F02LogY ^ 2)) = q11EdgeS004G018082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02LogY ^ 2) 5 q11EdgeS004G018082F02LogP5 q11EdgeS004G018082F02LogP6 q11EdgeS004G018082F02LogP5_exact hBridge19
def q11EdgeS004G018082F02LogPositive : QI := ⟨((1690340702401 : Rat) / 549755813888), ((3380681407169 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082F02LogPositive_exact : logPos q11EdgeS004G018082F02LogArgument q11EdgeS004G018082F02LogK = q11EdgeS004G018082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082F02LogArgument q11EdgeS004G018082F02LogK q11EdgeS004G018082F02LogDown q11EdgeS004G018082F02LogUp q11EdgeS004G018082F02LogY q11EdgeS004G018082F02LogH0 q11EdgeS004G018082F02LogP6 q11EdgeS004G018082F02LogPositive
    q11EdgeS004G018082F02LogDown_exact q11EdgeS004G018082F02LogUp_exact q11EdgeS004G018082F02LogY_exact q11EdgeS004G018082F02LogH0_exact q11EdgeS004G018082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F02LogDown = N3.frac (371834970865) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G018082F02LogUp = N3.frac (743669941731) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082F02LogY = N3.frac (-177920843023) (921590784753) := rfl
  have hBridge7 : q11EdgeS004G018082F02LogH0 = N3.frac (745958698418012088237302337101591024516937210688389591811436039517216529287271658014560416784562645969744908059130747028) (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415) := rfl
  have hBridge8 : q11EdgeS004G018082F02LogP6 = N3.frac (1006287162090062725785605917113017957107088841339313102399761701734590477696602896638104587682006427981593286739827117422630065063552321) (375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (371834970865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371834970864 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (921590784753 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921590784752 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-177920843023 : Int) * 1 < (0 : Int) * 921590784753 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177920843022 rfl
  have hBridge16 : q11EdgeS004G018082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082F02LogY) = N3.frac (177920843023) (921590784753) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-177920843023) (921590784753))
  have hInt18 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-177920843023 : Int) * (745958698418012088237302337101591024516937210688389591811436039517216529287271658014560416784562645969744908059130747028 : Int) * (678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495 : Int) = (-132721600482872527186985493892443205476623729867636442333349557803147506813221542737565543763075624943292507394142169243801511785644 : Int) * 921590784753 * 736597065393443030787648948810825390494164343791285246905339449259529456093861211194500682819774813925090949635442023415 := rfl
  have hBridge22 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0) = N3.frac (-132721600482872527186985493892443205476623729867636442333349557803147506813221542737565543763075624943292507394142169243801511785644) (678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-132721600482872527186985493892443205476623729867636442333349557803147506813221542737565543763075624943292507394142169243801511785644 : Int) * (678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495 : Int) = (-265443200965745054373970987784886410953247459735272884666699115606295013626443085475131087526151249886585014788284338487603023571288 : Int) * 1 * 678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0)) = N3.frac (-265443200965745054373970987784886410953247459735272884666699115606295013626443085475131087526151249886585014788284338487603023571288) (678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345935877046464693818724685249135988442192030078355650811996709370936929966762142997746451559092879108935142357351912822539965093640159510150862763261441073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177920843023 : Int) * (1006287162090062725785605917113017957107088841339313102399761701734590477696602896638104587682006427981593286739827117422630065063552321 : Int) * (345935877046464693818724685249135988442192030078355650811996709370936929966762142997746451559092879108935142357351912822539965093640159510150862763261441073 : Int) = (179039460202286206822724284731605217296230500940446879570715126326927419191447866593115300785226405114590013903467408001110352153972569023388306383 : Int) * 921590784753 * 375368203295544714059531562722646238736735688005310693020122212427403032720569891635501992126648565788575390439836086535066079754477450867205441 := rfl
  have hBridge32 : ((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) = N3.frac (179039460202286206822724284731605217296230500940446879570715126326927419191447866593115300785226405114590013903467408001110352153972569023388306383) (345935877046464693818724685249135988442192030078355650811996709370936929966762142997746451559092879108935142357351912822539965093640159510150862763261441073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (921590784753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-177920843023 : Int) * (-177920843023 : Int) * (849329574541650377271009 : Int) = (31655826382015007778529 : Int) * 921590784753 * 921590784753 := rfl
  have hBridge37 : (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) = N3.frac (31655826382015007778529) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082F02LogY ^ 2) = (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogY) := pow_two q11EdgeS004G018082F02LogY
  have hBridge39 : (q11EdgeS004G018082F02LogY ^ 2) = N3.frac (31655826382015007778529) (849329574541650377271009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 849329574541650377271009 - (31655826382015007778529 : Int) * 1) * (849329574541650377271009 : Int) = (817673748159635369492480 : Int) * 1 * 849329574541650377271009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2)) = N3.frac (817673748159635369492480) (849329574541650377271009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (345935877046464693818724685249135988442192030078355650811996709370936929966762142997746451559092879108935142357351912822539965093640159510150862763261441073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (849329574541650377271009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (333042312061396632730678904893871734814677161493901018355449982560460720392428266242700375548307864725042489746793128434956770798545365660414246411367874560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (817673748159635369492480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (179039460202286206822724284731605217296230500940446879570715126326927419191447866593115300785226405114590013903467408001110352153972569023388306383 : Int) * 849329574541650377271009 * (333042312061396632730678904893871734814677161493901018355449982560460720392428266242700375548307864725042489746793128434956770798545365660414246411367874560 : Int) = (179039460202286206822724284731605217296230500940446879570715126326927419191447866593115300785226405114590013903467408001110352153972569023388306383 : Int) * 345935877046464693818724685249135988442192030078355650811996709370936929966762142997746451559092879108935142357351912822539965093640159510150862763261441073 * (817673748159635369492480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2))) = N3.frac (179039460202286206822724284731605217296230500940446879570715126326927419191447866593115300785226405114590013903467408001110352153972569023388306383) (333042312061396632730678904893871734814677161493901018355449982560460720392428266242700375548307864725042489746793128434956770798545365660414246411367874560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (333042312061396632730678904893871734814677161493901018355449982560460720392428266242700375548307864725042489746793128434956770798545365660414246411367874560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (179039460202286206822724284731605217296230500940446879570715126326927419191447866593115300785226405114590013903467408001110352153972569023388306383 : Int) * (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 : Int) = (179039460202286206822724284731605217296230500940446879570715126326927419191447866593115300785226405114590013903467408001110352153972569023388306383 : Int) * 1 * 333042312061396632730678904893871734814677161493901018355449982560460720392428266242700375548307864725042489746793128434956770798545365660414246411367874560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2)))) = N3.frac (179039460202286206822724284731605217296230500940446879570715126326927419191447866593115300785226405114590013903467408001110352153972569023388306383) (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G018082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G018082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G018082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((743669941731 : Int) * 549755813888 - (371834970865 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G018082F02LogUp - q11EdgeS004G018082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (743669941730 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (371834970865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (743669941730 : Int) = (1 : Int) * 1099511627776 * (371834970865 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082F02LogUp - q11EdgeS004G018082F02LogDown) / q11EdgeS004G018082F02LogDown) = N3.frac (1) (743669941730) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (33304231206139663273067890489387173481467716149390101835544998256046072039242826624270037554830786472504248974679312843495677079854536566041424641136787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-265443200965745054373970987784886410953247459735272884666699115606295013626443085475131087526151249886585014788284338487603023571288 : Int) * 166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 - (179039460202286206822724284731605217296230500940446879570715126326927419191447866593115300785226405114590013903467408001110352153972569023388306383 : Int) * 678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495) * (33304231206139663273067890489387173481467716149390101835544998256046072039242826624270037554830786472504248974679312843495677079854536566041424641136787456 : Int) = (-13022756259237018141728960581656117130731333663633769811545366006701506170870603835451987451436815520548254255292426144929639469461535576341533488697256131 : Int) * 678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495 * 166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2))))) = N3.frac (-13022756259237018141728960581656117130731333663633769811545366006701506170870603835451987451436815520548254255292426144929639469461535576341533488697256131) (33304231206139663273067890489387173481467716149390101835544998256046072039242826624270037554830786472504248974679312843495677079854536566041424641136787456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (33304231206139663273067890489387173481467716149390101835544998256046072039242826624270037554830786472504248974679312843495677079854536566041424641136787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13022756259237018141728960581656117130731333663633769811545366006701506170870603835451987451436815520548254255292426144929639469461535576341533488697256131 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 33304231206139663273067890489387173481467716149390101835544998256046072039242826624270037554830786472504248974679312843495677079854536566041424641136787456) * (3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000 : Int) = (9765712122633385993551238530392888404670350736167407645930449710409324287038963814626977596217281197018981789675818218133399412488760335002543473372569641450214728675501 : Int) * 33304231206139663273067890489387173481467716149390101835544998256046072039242826624270037554830786472504248974679312843495677079854536566041424641136787456 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2))))) + ((q11EdgeS004G018082F02LogK : Rat) * L2.lo)) = N3.frac (9765712122633385993551238530392888404670350736167407645930449710409324287038963814626977596217281197018981789675818218133399412488760335002543473372569641450214728675501) (3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-265443200965745054373970987784886410953247459735272884666699115606295013626443085475131087526151249886585014788284338487603023571288 : Int) * 166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 + (179039460202286206822724284731605217296230500940446879570715126326927419191447866593115300785226405114590013903467408001110352153972569023388306383 : Int) * 678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495) * (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 : Int) = (-65113780938106170304072389262832016190446233725707847176833070892077278200498180794364204070953476032288461047282102917713381345086973573762529396709667889 : Int) * 678841067542700021444188134434444097767174584061561853937963147748938576205060811650606952797870615631969120431425013621064050991495 * 166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2))))) = N3.frac (-65113780938106170304072389262832016190446233725707847176833070892077278200498180794364204070953476032288461047282102917713381345086973573762529396709667889) (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743669941730 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-65113780938106170304072389262832016190446233725707847176833070892077278200498180794364204070953476032288461047282102917713381345086973573762529396709667889 : Int) * 743669941730 + (1 : Int) * 166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280) * (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 : Int) = (-65113780937882252209919867764542765369838193621578548632638499806252406735607179921134364200817368053473710071852059238148464416254039841738484796455138353 : Int) * 166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 * 743669941730 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2))))) + ((q11EdgeS004G018082F02LogUp - q11EdgeS004G018082F02LogDown) / q11EdgeS004G018082F02LogDown)) = N3.frac (-65113780937882252209919867764542765369838193621578548632638499806252406735607179921134364200817368053473710071852059238148464416254039841738484796455138353) (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-65113780937882252209919867764542765369838193621578548632638499806252406735607179921134364200817368053473710071852059238148464416254039841738484796455138353 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280) * (3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000 : Int) = (9765712129467470285000929176066474522713204510406470522863071153795209080599649243485290677145087673895704357109763705123609738786913656479605213752427767444916793495379 : Int) * 166521156030698316365339452446935867407338580746950509177724991280230360196214133121350187774153932362521244873396564217478385399272682830207123205683937280 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2))))) + ((q11EdgeS004G018082F02LogUp - q11EdgeS004G018082F02LogDown) / q11EdgeS004G018082F02LogDown)) + ((q11EdgeS004G018082F02LogK : Rat) * L2.hi)) = N3.frac (9765712129467470285000929176066474522713204510406470522863071153795209080599649243485290677145087673895704357109763705123609738786913656479605213752427767444916793495379) (3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3380681404802 : Int) * 3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000 ≤ (9765712122633385993551238530392888404670350736167407645930449710409324287038963814626977596217281197018981789675818218133399412488760335002543473372569641450214728675501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1453706992721118118887636088823166614752085818661089954573854973326525783927531641649665275416066924097613358589700131932225614449556387666768065515077590730289002315776 rfl
  have hInt115 : (9765712122633385993551238530392888404670350736167407645930449710409324287038963814626977596217281197018981789675818218133399412488760335002543473372569641450214728675501 : Int) * 1099511627776 < ((3380681404802 : Int)+1) * 3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1722432000173976111103121900048138229290474391508711932513489983648082831875502818825306262634659630058141586657884482201196958626170747613976929710522409269710997684223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2))))) + ((q11EdgeS004G018082F02LogK : Rat) * L2.lo))) = N3.frac (3380681404802) 1099511627776 := root129_rdn_cert (3380681404802 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3380681407169 : Int)-1) * 3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000 < (9765712129467470285000929176066474522713204510406470522863071153795209080599649243485290677145087673895704357109763705123609738786913656479605213752427767444916793495379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 863993453169130596959359035930942247991868137909990197932505041317499716236459038233125979237974394832742661459689936941076517344329124133426038121244032982613024047103 rfl
  have hInt119 : (9765712129467470285000929176066474522713204510406470522863071153795209080599649243485290677145087673895704357109763705123609738786913656479605213752427767444916793495379 : Int) * 1099511627776 ≤ (3380681407169 : Int) * 3176138992895094229990757988871304844042560210169801887087344956974608615803034460474971538050726554155754945247584614133422573075727135280744995225600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2312145539725963633031398952940362596050692072259811689154839915657108899566575422241845558812752159323012283787894677192346055731398011147318957104355967017386975952896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2))))) + ((q11EdgeS004G018082F02LogUp - q11EdgeS004G018082F02LogDown) / q11EdgeS004G018082F02LogDown)) + ((q11EdgeS004G018082F02LogK : Rat) * L2.hi))) = N3.frac (3380681407169) 1099511627776 := root129_rup_cert (3380681407169 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082F02LogPositive.lo = N3.frac (1690340702401) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G018082F02LogPositive.hi = N3.frac (3380681407169) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3380681404802 : Int) * 549755813888 = (1690340702401 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2))))) + ((q11EdgeS004G018082F02LogK : Rat) * L2.lo))) = q11EdgeS004G018082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3380681407169 : Int) * 1099511627776 = (3380681407169 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082F02LogY * q11EdgeS004G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F02LogY) * q11EdgeS004G018082F02LogP6) / ((1 : Rat) - (q11EdgeS004G018082F02LogY ^ 2))))) + ((q11EdgeS004G018082F02LogUp - q11EdgeS004G018082F02LogDown) / q11EdgeS004G018082F02LogDown)) + ((q11EdgeS004G018082F02LogK : Rat) * L2.hi))) = q11EdgeS004G018082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082F02LogValue : QI := ⟨((1690340702401 : Rat) / 549755813888), ((3380681407169 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082F02LogValue_exact : logI q11EdgeS004G018082F02LogArgument = q11EdgeS004G018082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082F02LogArgument q11EdgeS004G018082F02LogK q11EdgeS004G018082F02LogPositive q11EdgeS004G018082F02LogValue q11EdgeS004G018082F02LogK_exact q11EdgeS004G018082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F02LogArgument = N3.frac (44010268036200714596803734307012310522928041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (44010268036200714596803734307012310522928041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44010268036200714596803734307012310522928040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082F02LogPositive.lo = N3.frac (1690340702401) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G018082F02LogPositive.hi = N3.frac (3380681407169) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G018082F02LogValue.lo = N3.frac (1690340702401) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G018082F02LogValue.hi = N3.frac (3380681407169) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1690340702401 : Int) * 549755813888 = (1690340702401 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G018082F02LogPositive.lo = q11EdgeS004G018082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3380681407169 : Int) * 1099511627776 = (3380681407169 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G018082F02LogPositive.hi = q11EdgeS004G018082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082F02AtanMagnitude : Rat := ((6546505323773413868429 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082F02AtanReduced : Rat := ((1074027970775000000000 : Rat) / 6546505323773413868429)
def q11EdgeS004G018082F02AtanRatio : Rat := ((-132376084745494933437 : Rat) / 1603532309756979733748)
def q11EdgeS004G018082F02AtanDown : Rat := ((-90767765347 : Rat) / 1099511627776)
def q11EdgeS004G018082F02AtanUp : Rat := ((-45383882673 : Rat) / 549755813888)
def q11EdgeS004G018082F02AtanIndex : Nat := 1
theorem q11EdgeS004G018082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082F02AtanArgument = q11EdgeS004G018082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082F02AtanArgument = N3.frac (6546505323773413868429) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (6546505323773413868429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6546505323773413868429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082F02AtanMagnitude = N3.frac (6546505323773413868429) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6546505323773413868429 : Int) * 1074027970775000000000 = (6546505323773413868429 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082F02AtanArgument = q11EdgeS004G018082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082F02AtanMagnitude = q11EdgeS004G018082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G018082F02AtanMagnitude = N3.frac (6546505323773413868429) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (6546505323773413868429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5472477352998413868428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6546505323773413868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6546505323773413868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (6546505323773413868429 : Int) = (1074027970775000000000 : Int) * 1 * (6546505323773413868429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082F02AtanMagnitude) = N3.frac (1074027970775000000000) (6546505323773413868429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082F02AtanReduced = N3.frac (1074027970775000000000) (6546505323773413868429) := rfl
  have hInt14 : (6546505323773413868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6546505323773413868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 6546505323773413868429 = (1074027970775000000000 : Int) * 6546505323773413868429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082F02AtanMagnitude) = q11EdgeS004G018082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082F02AtanIndex_exact : atIdx q11EdgeS004G018082F02AtanReduced = q11EdgeS004G018082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G018082F02AtanReduced = N3.frac (1074027970775000000000) (6546505323773413868429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6546505323773413868429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6546505323773413868428 rfl
  have hInt12 : (1 : Int) * 6546505323773413868429 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2045718442426586131571 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6546505323773413868429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6546505323773413868428 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1074027970775000000000 : Int) * 8 < (3 : Int) * 6546505323773413868429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11047292205120241605286 rfl
  have hBridge25 : q11EdgeS004G018082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G018082F02AtanIndex]
theorem q11EdgeS004G018082F02AtanRatio_exact : (q11EdgeS004G018082F02AtanReduced - (q11EdgeS004G018082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082F02AtanReduced * ((q11EdgeS004G018082F02AtanIndex : Rat) / 4)) = q11EdgeS004G018082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G018082F02AtanReduced = N3.frac (1074027970775000000000) (6546505323773413868429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G018082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G018082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G018082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6546505323773413868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26186021295093655473716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 4 - (1 : Int) * 6546505323773413868429) * (26186021295093655473716 : Int) = (-2250393440673413868429 : Int) * 6546505323773413868429 * 4 := rfl
  have hBridge16 : (q11EdgeS004G018082F02AtanReduced - ((q11EdgeS004G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2250393440673413868429) (26186021295093655473716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6546505323773413868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6546505323773413868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (1 : Int) * (6546505323773413868429 : Int) = (268506992693750000000 : Int) * 6546505323773413868429 * 4 := rfl
  have hBridge22 : (q11EdgeS004G018082F02AtanReduced * ((q11EdgeS004G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (268506992693750000000) (6546505323773413868429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6546505323773413868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6546505323773413868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6546505323773413868429 + (268506992693750000000 : Int) * 1) * (6546505323773413868429 : Int) = (6815012316467163868429 : Int) * 1 * 6546505323773413868429 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082F02AtanReduced * ((q11EdgeS004G018082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6815012316467163868429) (6546505323773413868429) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26186021295093655473716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6546505323773413868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1603532309756979733748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6815012316467163868429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2250393440673413868429 : Int) * 6546505323773413868429 * (1603532309756979733748 : Int) = (-132376084745494933437 : Int) * 26186021295093655473716 * (6815012316467163868429 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082F02AtanReduced - ((q11EdgeS004G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082F02AtanReduced * ((q11EdgeS004G018082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-132376084745494933437) (1603532309756979733748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082F02AtanRatio = N3.frac (-132376084745494933437) (1603532309756979733748) := rfl
  have hInt35 : (1603532309756979733748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1603532309756979733748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-132376084745494933437 : Int) * 1603532309756979733748 = (-132376084745494933437 : Int) * 1603532309756979733748 := rfl
  have hBridge38 : ((q11EdgeS004G018082F02AtanReduced - ((q11EdgeS004G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082F02AtanReduced * ((q11EdgeS004G018082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082F02AtanDown_exact : rdn q11EdgeS004G018082F02AtanRatio = q11EdgeS004G018082F02AtanDown := by
  have hBridge1 : q11EdgeS004G018082F02AtanRatio = N3.frac (-132376084745494933437) (1603532309756979733748) := rfl
  have hInt2 : 0 < (1603532309756979733748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-90767765347 : Int) * 1603532309756979733748 ≤ (-132376084745494933437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221598122196360484444 rfl
  have hInt4 : (-132376084745494933437 : Int) * 1099511627776 < ((-90767765347 : Int)+1) * 1603532309756979733748 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381934187560619249303 rfl
  have hBridge5 : (rdn q11EdgeS004G018082F02AtanRatio) = N3.frac (-90767765347) 1099511627776 := root129_rdn_cert (-90767765347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90767765347 : Int) * 1099511627776 = (-90767765347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082F02AtanRatio) = q11EdgeS004G018082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082F02AtanUp_exact : rup q11EdgeS004G018082F02AtanRatio = q11EdgeS004G018082F02AtanUp := by
  have hBridge1 : q11EdgeS004G018082F02AtanRatio = N3.frac (-132376084745494933437) (1603532309756979733748) := rfl
  have hInt2 : 0 < (1603532309756979733748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-90767765346 : Int)-1) * 1603532309756979733748 < (-132376084745494933437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1221598122196360484443 rfl
  have hInt4 : (-132376084745494933437 : Int) * 1099511627776 ≤ (-90767765346 : Int) * 1603532309756979733748 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381934187560619249304 rfl
  have hBridge5 : (rup q11EdgeS004G018082F02AtanRatio) = N3.frac (-90767765346) 1099511627776 := root129_rup_cert (-90767765346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082F02AtanUp = N3.frac (-45383882673) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90767765346 : Int) * 549755813888 = (-45383882673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082F02AtanRatio) = q11EdgeS004G018082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082F02AtanH0 : Rat := ((1275321844622369255482095615725017521094982933264978564922019120539195163804694718922362825762483836287799510147647588348939 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G018082F02AtanH1 : Rat := ((351003728011507831680028477623493103315493870446379416325045696585679957557166116921750878163666509 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G018082F02AtanH2 : Rat := ((174070876706362980040781128296939561286493126380095537049730126441621381659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G018082F02AtanH3 : Rat := ((143926012025307128342135861550227343580864318152559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G018082F02AtanH4 : Rat := ((13224034930726128435494255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G018082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082F02AtanP1 : Rat := ((8238787226088054030409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082F02AtanP2 : Rat := ((67877614956751691917870723023139269096707281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082F02AtanP3 : Rat := ((559229227043009279398332960662422300828538826975676002882945707929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082F02AtanP4 : Rat := ((4607370612217040991070097266239335338025770837992979569032305635998158587987476198412961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082F02AtanP5 : Rat := ((37959146145787254408740389702005842883789139041786345070416644090689521089408979892838398290922404585433731049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082F02AtanP6 : Rat := ((312737328379121621145363331474099530518531894152592065089706101782672646308541612674592309844873400540106984078045962866242973469041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082F02AtanH6_exact : hsum (-q11EdgeS004G018082F02AtanDown ^ 2) 6 0 = q11EdgeS004G018082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge8 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (-8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082F02AtanH5_exact : hsum (-q11EdgeS004G018082F02AtanDown ^ 2) 5 1 = q11EdgeS004G018082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge8 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (-8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8238787226088054030409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH6)) = q11EdgeS004G018082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F02AtanDown ^ 2) 5 0 q11EdgeS004G018082F02AtanH6 q11EdgeS004G018082F02AtanH5 q11EdgeS004G018082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e09edd43de6d8f4 : q11EdgeS004G018082F02AtanH4 = N3.frac (13224034930726128435494255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanH4_exact : hsum (-q11EdgeS004G018082F02AtanDown ^ 2) 4 2 = q11EdgeS004G018082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge8 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (-8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F02AtanH4 = N3.frac (13224034930726128435494255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e09edd43de6d8f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8238787226088054030409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8238787226088054030409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH5) = N3.frac (-8238787226088054030409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8238787226088054030409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13224034930726128435494255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH5)) = N3.frac (13224034930726128435494255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13224034930726128435494255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13224034930726128435494255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH5)) = q11EdgeS004G018082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F02AtanDown ^ 2) 4 1 q11EdgeS004G018082F02AtanH5 q11EdgeS004G018082F02AtanH4 q11EdgeS004G018082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7cb86e4f9a2319f6 : q11EdgeS004G018082F02AtanH3 = N3.frac (143926012025307128342135861550227343580864318152559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanH3_exact : hsum (-q11EdgeS004G018082F02AtanDown ^ 2) 3 3 = q11EdgeS004G018082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge8 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (-8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F02AtanH3 = N3.frac (143926012025307128342135861550227343580864318152559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7cb86e4f9a2319f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F02AtanH4 = N3.frac (13224034930726128435494255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e09edd43de6d8f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8238787226088054030409 : Int) * (13224034930726128435494255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-108950010064608651432705269812096480724714800295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH4) = N3.frac (-108950010064608651432705269812096480724714800295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-108950010064608651432705269812096480724714800295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143926012025307128342135861550227343580864318152559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH4)) = N3.frac (143926012025307128342135861550227343580864318152559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143926012025307128342135861550227343580864318152559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143926012025307128342135861550227343580864318152559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH4)) = q11EdgeS004G018082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F02AtanDown ^ 2) 3 2 q11EdgeS004G018082F02AtanH4 q11EdgeS004G018082F02AtanH3 q11EdgeS004G018082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_94ea86bbb8ab95d9 : q11EdgeS004G018082F02AtanH2 = N3.frac (174070876706362980040781128296939561286493126380095537049730126441621381659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanH2_exact : hsum (-q11EdgeS004G018082F02AtanDown ^ 2) 2 4 = q11EdgeS004G018082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge8 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (-8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F02AtanH2 = N3.frac (174070876706362980040781128296939561286493126380095537049730126441621381659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_94ea86bbb8ab95d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F02AtanH3 = N3.frac (143926012025307128342135861550227343580864318152559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7cb86e4f9a2319f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8238787226088054030409 : Int) * (143926012025307128342135861550227343580864318152559 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-169396541339413717593064855321874356085555882118147960861777497269595233 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH3) = N3.frac (-169396541339413717593064855321874356085555882118147960861777497269595233) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-169396541339413717593064855321874356085555882118147960861777497269595233 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174070876706362980040781128296939561286493126380095537049730126441621381659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH3)) = N3.frac (174070876706362980040781128296939561286493126380095537049730126441621381659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174070876706362980040781128296939561286493126380095537049730126441621381659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174070876706362980040781128296939561286493126380095537049730126441621381659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH3)) = q11EdgeS004G018082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F02AtanDown ^ 2) 2 3 q11EdgeS004G018082F02AtanH3 q11EdgeS004G018082F02AtanH2 q11EdgeS004G018082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e274b3e2d7b067f : q11EdgeS004G018082F02AtanH1 = N3.frac (351003728011507831680028477623493103315493870446379416325045696585679957557166116921750878163666509) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanH1_exact : hsum (-q11EdgeS004G018082F02AtanDown ^ 2) 1 5 = q11EdgeS004G018082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge8 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (-8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F02AtanH1 = N3.frac (351003728011507831680028477623493103315493870446379416325045696585679957557166116921750878163666509) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e274b3e2d7b067f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F02AtanH2 = N3.frac (174070876706362980040781128296939561286493126380095537049730126441621381659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_94ea86bbb8ab95d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8238787226088054030409 : Int) * (174070876706362980040781128296939561286493126380095537049730126441621381659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1434132915442331915150103894482995593952375742468290716216168704986297196639573832037866180868531 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH2) = N3.frac (-1434132915442331915150103894482995593952375742468290716216168704986297196639573832037866180868531) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1434132915442331915150103894482995593952375742468290716216168704986297196639573832037866180868531 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351003728011507831680028477623493103315493870446379416325045696585679957557166116921750878163666509 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH2)) = N3.frac (351003728011507831680028477623493103315493870446379416325045696585679957557166116921750878163666509) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351003728011507831680028477623493103315493870446379416325045696585679957557166116921750878163666509 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351003728011507831680028477623493103315493870446379416325045696585679957557166116921750878163666509 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH2)) = q11EdgeS004G018082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F02AtanDown ^ 2) 1 4 q11EdgeS004G018082F02AtanH2 q11EdgeS004G018082F02AtanH1 q11EdgeS004G018082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9913f1b216394585 : q11EdgeS004G018082F02AtanH0 = N3.frac (1275321844622369255482095615725017521094982933264978564922019120539195163804694718922362825762483836287799510147647588348939) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanH0_exact : hsum (-q11EdgeS004G018082F02AtanDown ^ 2) 0 6 = q11EdgeS004G018082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge8 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (-8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F02AtanH0 = N3.frac (1275321844622369255482095615725017521094982933264978564922019120539195163804694718922362825762483836287799510147647588348939) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9913f1b216394585
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F02AtanH1 = N3.frac (351003728011507831680028477623493103315493870446379416325045696585679957557166116921750878163666509) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e274b3e2d7b067f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8238787226088054030409 : Int) * (351003728011507831680028477623493103315493870446379416325045696585679957557166116921750878163666509 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2891845030650496397584374416473356698221434185487073929157260948425409093641672419311624111184390272972559978862420872181 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH1) = N3.frac (-2891845030650496397584374416473356698221434185487073929157260948425409093641672419311624111184390272972559978862420872181) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2891845030650496397584374416473356698221434185487073929157260948425409093641672419311624111184390272972559978862420872181 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275321844622369255482095615725017521094982933264978564922019120539195163804694718922362825762483836287799510147647588348939 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH1)) = N3.frac (1275321844622369255482095615725017521094982933264978564922019120539195163804694718922362825762483836287799510147647588348939) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275321844622369255482095615725017521094982933264978564922019120539195163804694718922362825762483836287799510147647588348939 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275321844622369255482095615725017521094982933264978564922019120539195163804694718922362825762483836287799510147647588348939 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082F02AtanDown ^ 2)) * q11EdgeS004G018082F02AtanH1)) = q11EdgeS004G018082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F02AtanDown ^ 2) 0 5 q11EdgeS004G018082F02AtanH1 q11EdgeS004G018082F02AtanH0 q11EdgeS004G018082F02AtanH1_exact hBridge33
theorem q11EdgeS004G018082F02AtanP0_exact : (q11EdgeS004G018082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G018082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4946ae7a3cd4596e : q11EdgeS004G018082F02AtanP1 = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanP1_exact : (q11EdgeS004G018082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G018082F02AtanP1 = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4946ae7a3cd4596e
  have hBridge2 : q11EdgeS004G018082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge10 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8238787226088054030409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F02AtanP0 * (q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8238787226088054030409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8238787226088054030409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F02AtanP0 * (q11EdgeS004G018082F02AtanDown ^ 2)) = q11EdgeS004G018082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02AtanDown ^ 2) 0 q11EdgeS004G018082F02AtanP0 q11EdgeS004G018082F02AtanP1 q11EdgeS004G018082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d1c53cdfc6d88ab9 : q11EdgeS004G018082F02AtanP2 = N3.frac (67877614956751691917870723023139269096707281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanP2_exact : (q11EdgeS004G018082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G018082F02AtanP2 = N3.frac (67877614956751691917870723023139269096707281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1c53cdfc6d88ab9
  have hBridge2 : q11EdgeS004G018082F02AtanP1 = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4946ae7a3cd4596e
  have hBridge3 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge10 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8238787226088054030409 : Int) * (8238787226088054030409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (67877614956751691917870723023139269096707281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F02AtanP1 * (q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (67877614956751691917870723023139269096707281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67877614956751691917870723023139269096707281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (67877614956751691917870723023139269096707281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F02AtanP1 * (q11EdgeS004G018082F02AtanDown ^ 2)) = q11EdgeS004G018082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02AtanDown ^ 2) 1 q11EdgeS004G018082F02AtanP1 q11EdgeS004G018082F02AtanP2 q11EdgeS004G018082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b2f1f58c1a7e1371 : q11EdgeS004G018082F02AtanP3 = N3.frac (559229227043009279398332960662422300828538826975676002882945707929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanP3_exact : (q11EdgeS004G018082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G018082F02AtanP3 = N3.frac (559229227043009279398332960662422300828538826975676002882945707929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2f1f58c1a7e1371
  have hBridge2 : q11EdgeS004G018082F02AtanP2 = N3.frac (67877614956751691917870723023139269096707281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1c53cdfc6d88ab9
  have hBridge3 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge10 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67877614956751691917870723023139269096707281 : Int) * (8238787226088054030409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (559229227043009279398332960662422300828538826975676002882945707929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F02AtanP2 * (q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (559229227043009279398332960662422300828538826975676002882945707929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (559229227043009279398332960662422300828538826975676002882945707929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (559229227043009279398332960662422300828538826975676002882945707929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F02AtanP2 * (q11EdgeS004G018082F02AtanDown ^ 2)) = q11EdgeS004G018082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02AtanDown ^ 2) 2 q11EdgeS004G018082F02AtanP2 q11EdgeS004G018082F02AtanP3 q11EdgeS004G018082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ca9be7a90972d467 : q11EdgeS004G018082F02AtanP4 = N3.frac (4607370612217040991070097266239335338025770837992979569032305635998158587987476198412961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanP4_exact : (q11EdgeS004G018082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G018082F02AtanP4 = N3.frac (4607370612217040991070097266239335338025770837992979569032305635998158587987476198412961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca9be7a90972d467
  have hBridge2 : q11EdgeS004G018082F02AtanP3 = N3.frac (559229227043009279398332960662422300828538826975676002882945707929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2f1f58c1a7e1371
  have hBridge3 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge10 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (559229227043009279398332960662422300828538826975676002882945707929 : Int) * (8238787226088054030409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4607370612217040991070097266239335338025770837992979569032305635998158587987476198412961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F02AtanP3 * (q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (4607370612217040991070097266239335338025770837992979569032305635998158587987476198412961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4607370612217040991070097266239335338025770837992979569032305635998158587987476198412961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4607370612217040991070097266239335338025770837992979569032305635998158587987476198412961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F02AtanP3 * (q11EdgeS004G018082F02AtanDown ^ 2)) = q11EdgeS004G018082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02AtanDown ^ 2) 3 q11EdgeS004G018082F02AtanP3 q11EdgeS004G018082F02AtanP4 q11EdgeS004G018082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf876445474281ee : q11EdgeS004G018082F02AtanP5 = N3.frac (37959146145787254408740389702005842883789139041786345070416644090689521089408979892838398290922404585433731049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanP5_exact : (q11EdgeS004G018082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G018082F02AtanP5 = N3.frac (37959146145787254408740389702005842883789139041786345070416644090689521089408979892838398290922404585433731049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf876445474281ee
  have hBridge2 : q11EdgeS004G018082F02AtanP4 = N3.frac (4607370612217040991070097266239335338025770837992979569032305635998158587987476198412961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca9be7a90972d467
  have hBridge3 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge10 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4607370612217040991070097266239335338025770837992979569032305635998158587987476198412961 : Int) * (8238787226088054030409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (37959146145787254408740389702005842883789139041786345070416644090689521089408979892838398290922404585433731049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F02AtanP4 * (q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (37959146145787254408740389702005842883789139041786345070416644090689521089408979892838398290922404585433731049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37959146145787254408740389702005842883789139041786345070416644090689521089408979892838398290922404585433731049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (37959146145787254408740389702005842883789139041786345070416644090689521089408979892838398290922404585433731049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F02AtanP4 * (q11EdgeS004G018082F02AtanDown ^ 2)) = q11EdgeS004G018082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02AtanDown ^ 2) 4 q11EdgeS004G018082F02AtanP4 q11EdgeS004G018082F02AtanP5 q11EdgeS004G018082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f90f24bcf9f1cf09 : q11EdgeS004G018082F02AtanP6 = N3.frac (312737328379121621145363331474099530518531894152592065089706101782672646308541612674592309844873400540106984078045962866242973469041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanP6_exact : (q11EdgeS004G018082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G018082F02AtanP6 = N3.frac (312737328379121621145363331474099530518531894152592065089706101782672646308541612674592309844873400540106984078045962866242973469041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f90f24bcf9f1cf09
  have hBridge2 : q11EdgeS004G018082F02AtanP5 = N3.frac (37959146145787254408740389702005842883789139041786345070416644090689521089408979892838398290922404585433731049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf876445474281ee
  have hBridge3 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90767765347 : Int) * (-90767765347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8238787226088054030409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F02AtanDown ^ 2) = (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanDown) := pow_two q11EdgeS004G018082F02AtanDown
  have hBridge10 : (q11EdgeS004G018082F02AtanDown ^ 2) = N3.frac (8238787226088054030409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37959146145787254408740389702005842883789139041786345070416644090689521089408979892838398290922404585433731049 : Int) * (8238787226088054030409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (312737328379121621145363331474099530518531894152592065089706101782672646308541612674592309844873400540106984078045962866242973469041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F02AtanP5 * (q11EdgeS004G018082F02AtanDown ^ 2)) = N3.frac (312737328379121621145363331474099530518531894152592065089706101782672646308541612674592309844873400540106984078045962866242973469041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (312737328379121621145363331474099530518531894152592065089706101782672646308541612674592309844873400540106984078045962866242973469041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (312737328379121621145363331474099530518531894152592065089706101782672646308541612674592309844873400540106984078045962866242973469041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F02AtanP5 * (q11EdgeS004G018082F02AtanDown ^ 2)) = q11EdgeS004G018082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F02AtanDown ^ 2) 5 q11EdgeS004G018082F02AtanP5 q11EdgeS004G018082F02AtanP6 q11EdgeS004G018082F02AtanP5_exact hBridge19
def q11EdgeS004G018082F02AtanSeries : QI := ⟨((-1819258645950389523055044163398280106139516226328822245599874709763780980095972940593073125742313830799056187171041206191062556034606785816483711702848872490269 : Rat) / (6435 * 2 ^ 520)), ((-1819258645930272968530007565232129052359271384897993729873304276269206187232771387761908791238287238993552215051704484979241163194593771513401799381446344202979 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G018082F02AtanShifted : QI := ⟨((342531610647495938414631928268263001639522421263881865034705194668253758117131106844857484260064638438692567808573455450900289503373915149480892061172974178147952784185960307 : Rat) / (613689422607421875 * 2 ^ 520)), ((342531610649414402557356115271312044083384704309928816431618651551779316891378746042304622558975781598645937274114644766038180758162999929654269318918784199569758535228643469 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G018082F02AtanPositive : QI := ⟨((2966235957702085158867353688709459164049391411966060691838064537972880276563578632901781941398150982899450752154150083006851707164655870842789126678026207820928087140792215411 : Rat) / (613689422607421875 * 2 ^ 520)), ((2966235957704003623020610009993414042960021132861650443507235040639549396297988762076078390186994166439741043141749868947622576325625380151434660458708404094498977429353715853 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G018082F02AtanValue : QI := ⟨((774157174423 : Rat) / 549755813888), ((96769646803 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_f01a4ca5d36013e0 : q11EdgeS004G018082F02AtanSeries.lo = N3.frac (-1819258645950389523055044163398280106139516226328822245599874709763780980095972940593073125742313830799056187171041206191062556034606785816483711702848872490269) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e337f340ffbef148 : q11EdgeS004G018082F02AtanSeries.hi = N3.frac (-1819258645930272968530007565232129052359271384897993729873304276269206187232771387761908791238287238993552215051704484979241163194593771513401799381446344202979) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanSeries_exact : atser q11EdgeS004G018082F02AtanRatio = q11EdgeS004G018082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082F02AtanRatio q11EdgeS004G018082F02AtanDown q11EdgeS004G018082F02AtanUp q11EdgeS004G018082F02AtanH0 q11EdgeS004G018082F02AtanP6 q11EdgeS004G018082F02AtanSeries
    q11EdgeS004G018082F02AtanDown_exact q11EdgeS004G018082F02AtanUp_exact q11EdgeS004G018082F02AtanH0_exact q11EdgeS004G018082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F02AtanDown = N3.frac (-90767765347) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082F02AtanUp = N3.frac (-45383882673) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G018082F02AtanH0 = N3.frac (1275321844622369255482095615725017521094982933264978564922019120539195163804694718922362825762483836287799510147647588348939) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9913f1b216394585
  have hBridge7 : q11EdgeS004G018082F02AtanP6 = N3.frac (312737328379121621145363331474099530518531894152592065089706101782672646308541612674592309844873400540106984078045962866242973469041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f90f24bcf9f1cf09
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-90767765347 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90767765346 rfl
  have hBridge11 : q11EdgeS004G018082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-90767765347 : Int) * (1275321844622369255482095615725017521094982933264978564922019120539195163804694718922362825762483836287799510147647588348939 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-115758113934586406408785948207945873632213033385565334953826636886548974744461757984115149679604979208051349496063221623306946308416833 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanH0) = N3.frac (-115758113934586406408785948207945873632213033385565334953826636886548974744461757984115149679604979208051349496063221623306946308416833) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G018082F02AtanDown) = N3.frac (90767765347) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-90767765347) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (90767765347 : Int) * (312737328379121621145363331474099530518531894152592065089706101782672646308541612674592309844873400540106984078045962866242973469041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (28386468437563795162096572248299245794228968203377917975876593951803729150649230861032355848890186791146373793071941091723817763325460057122227 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G018082F02AtanDown) * q11EdgeS004G018082F02AtanP6) = N3.frac (28386468437563795162096572248299245794228968203377917975876593951803729150649230861032355848890186791146373793071941091723817763325460057122227) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (28386468437563795162096572248299245794228968203377917975876593951803729150649230861032355848890186791146373793071941091723817763325460057122227 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (28386468437563795162096572248299245794228968203377917975876593951803729150649230861032355848890186791146373793071941091723817763325460057122227 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G018082F02AtanDown) * q11EdgeS004G018082F02AtanP6) / (13 : Rat)) = N3.frac (28386468437563795162096572248299245794228968203377917975876593951803729150649230861032355848890186791146373793071941091723817763325460057122227) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-115758113934586406408785948207945873632213033385565334953826636886548974744461757984115149679604979208051349496063221623306946308416833 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (28386468437563795162096572248299245794228968203377917975876593951803729150649230861032355848890186791146373793071941091723817763325460057122227 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1819258645950389523055044163398280106139516226328822245599874709763780980095972940593073125742313830799056187171041206191062556034606785816483711702848872490269 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanH0) - (((-q11EdgeS004G018082F02AtanDown) * q11EdgeS004G018082F02AtanP6) / (13 : Rat))) = N3.frac (-1819258645950389523055044163398280106139516226328822245599874709763780980095972940593073125742313830799056187171041206191062556034606785816483711702848872490269) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-115758113934586406408785948207945873632213033385565334953826636886548974744461757984115149679604979208051349496063221623306946308416833 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (28386468437563795162096572248299245794228968203377917975876593951803729150649230861032355848890186791146373793071941091723817763325460057122227 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1819258645950361420451290975241069630532990410075485958921353365624984862267960654901213983003761408766765785886117971281007414812925979236898019497392321485539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanH0) + (((-q11EdgeS004G018082F02AtanDown) * q11EdgeS004G018082F02AtanP6) / (13 : Rat))) = N3.frac (-1819258645950361420451290975241069630532990410075485958921353365624984862267960654901213983003761408766765785886117971281007414812925979236898019497392321485539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-45383882673 : Int) * 1099511627776 - (-90767765347 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G018082F02AtanUp - q11EdgeS004G018082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1819258645950361420451290975241069630532990410075485958921353365624984862267960654901213983003761408766765785886117971281007414812925979236898019497392321485539 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1819258645930272968530007565232129052359271384897993729873304276269206187232771387761908791238287238993552215051704484979241163194593771513401799381446344202979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanH0) + (((-q11EdgeS004G018082F02AtanDown) * q11EdgeS004G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G018082F02AtanUp - q11EdgeS004G018082F02AtanDown)) = N3.frac (-1819258645930272968530007565232129052359271384897993729873304276269206187232771387761908791238287238993552215051704484979241163194593771513401799381446344202979) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G018082F02AtanSeries.lo = N3.frac (-1819258645950389523055044163398280106139516226328822245599874709763780980095972940593073125742313830799056187171041206191062556034606785816483711702848872490269) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f01a4ca5d36013e0
  have hBridge53 : q11EdgeS004G018082F02AtanSeries.hi = N3.frac (-1819258645930272968530007565232129052359271384897993729873304276269206187232771387761908791238287238993552215051704484979241163194593771513401799381446344202979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e337f340ffbef148
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1819258645950389523055044163398280106139516226328822245599874709763780980095972940593073125742313830799056187171041206191062556034606785816483711702848872490269 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1819258645950389523055044163398280106139516226328822245599874709763780980095972940593073125742313830799056187171041206191062556034606785816483711702848872490269 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanH0) - (((-q11EdgeS004G018082F02AtanDown) * q11EdgeS004G018082F02AtanP6) / (13 : Rat))) = q11EdgeS004G018082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1819258645930272968530007565232129052359271384897993729873304276269206187232771387761908791238287238993552215051704484979241163194593771513401799381446344202979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1819258645930272968530007565232129052359271384897993729873304276269206187232771387761908791238287238993552215051704484979241163194593771513401799381446344202979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G018082F02AtanDown * q11EdgeS004G018082F02AtanH0) + (((-q11EdgeS004G018082F02AtanDown) * q11EdgeS004G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G018082F02AtanUp - q11EdgeS004G018082F02AtanDown)) = q11EdgeS004G018082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4583115e2110e105 : q11EdgeS004G018082F02AtanShifted.lo = N3.frac (342531610647495938414631928268263001639522421263881865034705194668253758117131106844857484260064638438692567808573455450900289503373915149480892061172974178147952784185960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f76372fb6d9d94b : q11EdgeS004G018082F02AtanShifted.hi = N3.frac (342531610649414402557356115271312044083384704309928816431618651551779316891378746042304622558975781598645937274114644766038180758162999929654269318918784199569758535228643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanShifted_exact : atanS q11EdgeS004G018082F02AtanReduced = q11EdgeS004G018082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082F02AtanReduced q11EdgeS004G018082F02AtanRatio q11EdgeS004G018082F02AtanIndex q11EdgeS004G018082F02AtanSeries q11EdgeS004G018082F02AtanShifted
    q11EdgeS004G018082F02AtanIndex_exact q11EdgeS004G018082F02AtanRatio_exact q11EdgeS004G018082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082F02AtanSeries.lo = N3.frac (-1819258645950389523055044163398280106139516226328822245599874709763780980095972940593073125742313830799056187171041206191062556034606785816483711702848872490269) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f01a4ca5d36013e0
  have hBridge9 : q11EdgeS004G018082F02AtanSeries.hi = N3.frac (-1819258645930272968530007565232129052359271384897993729873304276269206187232771387761908791238287238993552215051704484979241163194593771513401799381446344202979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e337f340ffbef148
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1819258645950389523055044163398280106139516226328822245599874709763780980095972940593073125742313830799056187171041206191062556034606785816483711702848872490269 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (342531610647495938414631928268263001639522421263881865034705194668253758117131106844857484260064638438692567808573455450900289503373915149480892061172974178147952784185960307 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G018082F02AtanSeries.lo) = N3.frac (342531610647495938414631928268263001639522421263881865034705194668253758117131106844857484260064638438692567808573455450900289503373915149480892061172974178147952784185960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1819258645930272968530007565232129052359271384897993729873304276269206187232771387761908791238287238993552215051704484979241163194593771513401799381446344202979 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (342531610649414402557356115271312044083384704309928816431618651551779316891378746042304622558975781598645937274114644766038180758162999929654269318918784199569758535228643469 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G018082F02AtanSeries.hi) = N3.frac (342531610649414402557356115271312044083384704309928816431618651551779316891378746042304622558975781598645937274114644766038180758162999929654269318918784199569758535228643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082F02AtanShifted.lo = N3.frac (342531610647495938414631928268263001639522421263881865034705194668253758117131106844857484260064638438692567808573455450900289503373915149480892061172974178147952784185960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4583115e2110e105
  have hBridge21 : q11EdgeS004G018082F02AtanShifted.hi = N3.frac (342531610649414402557356115271312044083384704309928816431618651551779316891378746042304622558975781598645937274114644766038180758162999929654269318918784199569758535228643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f76372fb6d9d94b
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (342531610647495938414631928268263001639522421263881865034705194668253758117131106844857484260064638438692567808573455450900289503373915149480892061172974178147952784185960307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (342531610647495938414631928268263001639522421263881865034705194668253758117131106844857484260064638438692567808573455450900289503373915149480892061172974178147952784185960307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G018082F02AtanSeries.lo) = q11EdgeS004G018082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (342531610649414402557356115271312044083384704309928816431618651551779316891378746042304622558975781598645937274114644766038180758162999929654269318918784199569758535228643469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (342531610649414402557356115271312044083384704309928816431618651551779316891378746042304622558975781598645937274114644766038180758162999929654269318918784199569758535228643469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G018082F02AtanSeries.hi) = q11EdgeS004G018082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9f40c77c340cc5a2 : q11EdgeS004G018082F02AtanPositive.lo = N3.frac (2966235957702085158867353688709459164049391411966060691838064537972880276563578632901781941398150982899450752154150083006851707164655870842789126678026207820928087140792215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b39c6447006f1649 : q11EdgeS004G018082F02AtanPositive.hi = N3.frac (2966235957704003623020610009993414042960021132861650443507235040639549396297988762076078390186994166439741043141749868947622576325625380151434660458708404094498977429353715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F02AtanPositive_exact : atanP q11EdgeS004G018082F02AtanMagnitude = q11EdgeS004G018082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082F02AtanMagnitude q11EdgeS004G018082F02AtanReduced q11EdgeS004G018082F02AtanShifted q11EdgeS004G018082F02AtanPositive
    q11EdgeS004G018082F02AtanReduced_exact q11EdgeS004G018082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F02AtanMagnitude = N3.frac (6546505323773413868429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (6546505323773413868429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5472477352998413868428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082F02AtanShifted.lo = N3.frac (342531610647495938414631928268263001639522421263881865034705194668253758117131106844857484260064638438692567808573455450900289503373915149480892061172974178147952784185960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4583115e2110e105
  have hBridge24 : q11EdgeS004G018082F02AtanShifted.hi = N3.frac (342531610649414402557356115271312044083384704309928816431618651551779316891378746042304622558975781598645937274114644766038180758162999929654269318918784199569758535228643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f76372fb6d9d94b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (342531610649414402557356115271312044083384704309928816431618651551779316891378746042304622558975781598645937274114644766038180758162999929654269318918784199569758535228643469 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2966235957702085158867353688709459164049391411966060691838064537972880276563578632901781941398150982899450752154150083006851707164655870842789126678026207820928087140792215411 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082F02AtanShifted.hi) = N3.frac (2966235957702085158867353688709459164049391411966060691838064537972880276563578632901781941398150982899450752154150083006851707164655870842789126678026207820928087140792215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (342531610647495938414631928268263001639522421263881865034705194668253758117131106844857484260064638438692567808573455450900289503373915149480892061172974178147952784185960307 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2966235957704003623020610009993414042960021132861650443507235040639549396297988762076078390186994166439741043141749868947622576325625380151434660458708404094498977429353715853 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082F02AtanShifted.lo) = N3.frac (2966235957704003623020610009993414042960021132861650443507235040639549396297988762076078390186994166439741043141749868947622576325625380151434660458708404094498977429353715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082F02AtanPositive.lo = N3.frac (2966235957702085158867353688709459164049391411966060691838064537972880276563578632901781941398150982899450752154150083006851707164655870842789126678026207820928087140792215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f40c77c340cc5a2
  have hBridge46 : q11EdgeS004G018082F02AtanPositive.hi = N3.frac (2966235957704003623020610009993414042960021132861650443507235040639549396297988762076078390186994166439741043141749868947622576325625380151434660458708404094498977429353715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b39c6447006f1649
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2966235957702085158867353688709459164049391411966060691838064537972880276563578632901781941398150982899450752154150083006851707164655870842789126678026207820928087140792215411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2966235957702085158867353688709459164049391411966060691838064537972880276563578632901781941398150982899450752154150083006851707164655870842789126678026207820928087140792215411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082F02AtanShifted.hi) = q11EdgeS004G018082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2966235957704003623020610009993414042960021132861650443507235040639549396297988762076078390186994166439741043141749868947622576325625380151434660458708404094498977429353715853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2966235957704003623020610009993414042960021132861650443507235040639549396297988762076078390186994166439741043141749868947622576325625380151434660458708404094498977429353715853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082F02AtanShifted.lo) = q11EdgeS004G018082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082F02AtanValue_exact : atanI q11EdgeS004G018082F02AtanArgument = q11EdgeS004G018082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082F02AtanArgument q11EdgeS004G018082F02AtanMagnitude q11EdgeS004G018082F02AtanPositive q11EdgeS004G018082F02AtanValue
    q11EdgeS004G018082F02AtanMagnitude_exact q11EdgeS004G018082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F02AtanArgument = N3.frac (6546505323773413868429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (6546505323773413868429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6546505323773413868429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082F02AtanPositive.lo = N3.frac (2966235957702085158867353688709459164049391411966060691838064537972880276563578632901781941398150982899450752154150083006851707164655870842789126678026207820928087140792215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f40c77c340cc5a2
  have hBridge10 : q11EdgeS004G018082F02AtanPositive.hi = N3.frac (2966235957704003623020610009993414042960021132861650443507235040639549396297988762076078390186994166439741043141749868947622576325625380151434660458708404094498977429353715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b39c6447006f1649
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1548314348846 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2966235957702085158867353688709459164049391411966060691838064537972880276563578632901781941398150982899450752154150083006851707164655870842789126678026207820928087140792215411 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 851009478818244232328373723126698940251853554940614572014599050944538162903247014010576549690032759027399682026314295326789429918650900979136540926531235210422456737842855936 rfl
  have hInt13 : (2966235957702085158867353688709459164049391411966060691838064537972880276563578632901781941398150982899450752154150083006851707164655870842789126678026207820928087140792215411 : Int) * 1099511627776 < ((1548314348846 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1255417377362923061025113846781861114199555601688097620017898944425323935083161062056807754721686566099195899209770610367641874668626349450680366577232220789577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G018082F02AtanPositive.lo) = N3.frac (1548314348846) 1099511627776 := root129_rdn_cert (1548314348846 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1548314348848 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2966235957704003623020610009993414042960021132861650443507235040639549396297988762076078390186994166439741043141749868947622576325625380151434660458708404094498977429353715853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 853956266613840284857749375181596936914892795585174802695613634749001992529954165340384687664821757245347371756367265052262671584208887539596641919418768516188161206206332927 rfl
  have hInt17 : (2966235957704003623020610009993414042960021132861650443507235040639549396297988762076078390186994166439741043141749868947622576325625380151434660458708404094498977429353715853 : Int) * 1099511627776 ≤ (1548314348848 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1252470589567327008495738194726963117536516361043537389336884360620860105456453910726999616746897567881248209479717640642168633003068362890220265584344687483811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G018082F02AtanPositive.hi) = N3.frac (1548314348848) 1099511627776 := root129_rup_cert (1548314348848 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082F02AtanValue.lo = N3.frac (774157174423) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G018082F02AtanValue.hi = N3.frac (96769646803) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1548314348846 : Int) * 549755813888 = (774157174423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082F02AtanPositive.lo) = q11EdgeS004G018082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1548314348848 : Int) * 68719476736 = (96769646803 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082F02AtanPositive.hi) = q11EdgeS004G018082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082F02 : EV := ⟨⟨((3878609237649 : Rat) / 1099511627776), ((3878609243085 : Rat) / 1099511627776)⟩, ⟨((1690340702401 : Rat) / 1099511627776), ((3380681407169 : Rat) / 2199023255552)⟩, ⟨((774157174423 : Rat) / 549755813888), ((96769646803 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G018082F02AtU_exact : edge q11EdgeS004G018082F02U q11EdgeS004G018082Y = q11EdgeS004G018082F02 := by
  refine q11Edge082_exact q11EdgeS004G018082F02U q11EdgeS004G018082Y q11EdgeS004G018082F02LogArgument q11EdgeS004G018082F02AtanArgument q11EdgeS004G018082F02LogValue q11EdgeS004G018082F02AtanValue q11EdgeS004G018082F02
    q11EdgeS004G018082F02LogArgument_exact q11EdgeS004G018082F02AtanArgument_exact q11EdgeS004G018082F02LogValue_exact q11EdgeS004G018082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F02U = N3.frac (6546505323773413868429) (1425974688813266605000) := rfl
  have hBridge5 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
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
  have hInt17 : 0 < (1425974688813266605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425974688813266604999 rfl
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (6546505323773413868429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6546505323773413868429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082F02LogValue.lo = N3.frac (1690340702401) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G018082F02LogValue.hi = N3.frac (3380681407169) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1690340702401 : Int) * (1099511627776 : Int) = (1690340702401 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.lo) = N3.frac (1690340702401) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3380681407169 : Int) * (2199023255552 : Int) = (3380681407169 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.hi) = N3.frac (3380681407169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082F02AtanValue.lo = N3.frac (774157174423) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G018082F02AtanValue.hi = N3.frac (96769646803) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1690340702401 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (590829074625 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.lo) - (1 : Rat)) = N3.frac (590829074625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12543006010115598580539289763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6546505323773413868429 : Int) * (590829074625 : Int) * (12543006010115598580539289763840 : Int) = (30942925459781457032488380580113 : Int) * 1425974688813266605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.lo) - (1 : Rat))) = N3.frac (30942925459781457032488380580113) (12543006010115598580539289763840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (774157174423 : Int) * (2449805861350702847761580032 : Int) = (2598332684707632567149453125 : Int) * 285194937762653321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082F02AtanValue.lo) = N3.frac (2598332684707632567149453125) (2449805861350702847761580032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12543006010115598580539289763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12543006010115598580539289763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((30942925459781457032488380580113 : Int) * 2449805861350702847761580032 + (2598332684707632567149453125 : Int) * 12543006010115598580539289763840) * (12543006010115598580539289763840 : Int) = (44246388805484535776293580580113 : Int) * 12543006010115598580539289763840 * 2449805861350702847761580032 := rfl
  have hBridge57 : ((q11EdgeS004G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F02AtanValue.lo)) = N3.frac (44246388805484535776293580580113) (12543006010115598580539289763840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3380681407169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1181658151617 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.hi) - (1 : Rat)) = N3.frac (1181658151617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6546505323773413868429 : Int) * (1181658151617 : Int) * (3135751502528899645134822440960000 : Int) = (7735731380440942359493765771599693 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.hi) - (1 : Rat))) = N3.frac (7735731380440942359493765771599693) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (306225732668837855970197504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (96769646803 : Int) * (306225732668837855970197504 : Int) = (324791585588873613069765625 : Int) * 285194937762653321 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082F02AtanValue.hi) = N3.frac (324791585588873613069765625) (306225732668837855970197504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (306225732668837855970197504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7735731380440942359493765771599693 : Int) * 306225732668837855970197504 + (324791585588873613069765625 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (11061597216871008157328165771599693 : Int) * 3135751502528899645134822440960000 * 306225732668837855970197504 := rfl
  have hBridge77 : ((q11EdgeS004G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F02AtanValue.hi)) = N3.frac (11061597216871008157328165771599693) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12543006010115598580539289763840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3878609237649 : Int) * 12543006010115598580539289763840 ≤ (44246388805484535776293580580113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6799174959461377480095357206528 rfl
  have hInt80 : (44246388805484535776293580580113 : Int) * 1099511627776 < ((3878609237649 : Int)+1) * 12543006010115598580539289763840 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5743831050654221100443932557311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F02AtanValue.lo))) = N3.frac (3878609237649) 1099511627776 := root129_rdn_cert (3878609237649 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3878609243085 : Int)-1) * 3135751502528899645134822440960000 < (11061597216871008157328165771599693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182304034295979681342603571232767 rfl
  have hInt84 : (11061597216871008157328165771599693 : Int) * 1099511627776 ≤ (3878609243085 : Int) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1953447468232919963792218869727232 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F02AtanValue.hi))) = N3.frac (3878609243085) 1099511627776 := root129_rup_cert (3878609243085 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082F02.g.lo = N3.frac (3878609237649) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3878609237649 : Int) * 1099511627776 = (3878609237649 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F02AtanValue.lo))) = q11EdgeS004G018082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082F02.g.hi = N3.frac (3878609243085) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3878609243085 : Int) * 1099511627776 = (3878609243085 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F02AtanValue.hi))) = q11EdgeS004G018082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082F02.l.lo = N3.frac (1690340702401) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1690340702401 : Int) * 1099511627776 = (1690340702401 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.lo) = q11EdgeS004G018082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082F02.l.hi = N3.frac (3380681407169) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3380681407169 : Int) * 2199023255552 = (3380681407169 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F02LogValue.hi) = q11EdgeS004G018082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082F02.a.lo = N3.frac (774157174423) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (774157174423 : Int) * 549755813888 = (774157174423 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G018082F02AtanValue.lo = q11EdgeS004G018082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082F02.a.hi = N3.frac (96769646803) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (96769646803 : Int) * 68719476736 = (96769646803 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G018082F02AtanValue.hi = q11EdgeS004G018082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082F02_exact : edge (q11EdgeS004G018082X + frequencyEdge 2) q11EdgeS004G018082Y = q11EdgeS004G018082F02 := by
  rw [q11EdgeS004G018082F02U_exact]
  exact q11EdgeS004G018082F02AtU_exact

end Li2Lean.P0.Q11Data
end
